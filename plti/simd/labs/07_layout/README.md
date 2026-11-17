# 第 7 章 · 布局、间接访问与冲突

前几章的输入都是一段连续的字节或整数。许多应用的数据是一组记录，每条记录有几个字段，热点循环只读其中一两个。本章用一个过滤任务比较三种记录布局：AoS、SoA 与 AoSoA。我们在 AoS 与 SoA 上各写一个 AVX-512 与 NEON 实现，测量布局转换本身的成本，并推导转换在重复多少次之后回本。本章后半讨论两类不连续访问：gather 能缩短代码，但不减少 cache line 请求，scatter 遇到重复地址时会丢失更新。后者是正确性问题，我们用一个故意断言错误结果的测试把它固定下来。

先修：第 3 章（shuffle 与转置）、第 5 章（compress 与变长输出）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | `Record`、`Columns`、`AoSoA` 的定义，契约、声明和 `*_impls()` 列表 |
| `scalar.cpp` | 标量参考实现、`to_soa`、标量 histogram |
| `x86.cpp` | AVX-512F 的 SoA / AoS 选择，以及 gather + scatter histogram 反例 |
| `neon.cpp` | NEON 的 AoS（`vld2q_u32`）与 SoA 选择 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 差分测试、保护页测试与 histogram 反例测试 |
| `bench.cpp` | 两种规模、两种选择率下各布局与转换成本的基准 |

```sh
cmake --build --preset release && ./build/release/labs/07_layout/ch07_test
./build/release/labs/07_layout/ch07_bench --benchmark_repetitions=10 --benchmark_report_aggregates_only=true
```

## 7.1 AoS、SoA 与 AoSoA

三种布局的差别在于同一字段的相邻值在内存中相距多远。AoS（array of structures）按记录存放，一条记录的全部字段相邻。SoA（structure of arrays）按字段存放，每个字段一个数组，同一字段的值相邻。AoSoA（array of structures of arrays）以固定条数为一组，组内按字段存放，组与组相邻。下图以本章任务的两字段记录为例，`ti` 与 `vi` 是第 i 条记录的 tag 与 value，每格 4 字节，AoSoA 的组大小取 16。

```text
AoS     t0 v0 t1 v1 t2 v2 ... t15 v15 t16 v16 ...
SoA     tags:   t0 t1 t2 ... t15 t16 ...
        values: v0 v1 v2 ... v15 v16 ...
AoSoA   [t0 ... t15  v0 ... v15] [t16 ... t31  v16 ... v31] ...
```

图中要看的是 16 个连续 tag 的位置。在 SoA 与 AoSoA 中它们占一段连续的 64 字节，一次向量 load 就能取到。在 AoS 中相邻两个 tag 相距 8 字节，中间夹着一个 value，16 个 tag 分散在 128 字节里。

一个例子说明布局如何影响内存流量。设记录有 `x`、`y`、`z`、`tag` 四个 32 位字段，共 16 字节，热点循环只检查 `tag`。在 AoS 中，一条 64 字节的 cache line 装 4 条记录，其中只有 4 个 `tag` 共 16 字节有用。扫描 2^20 条记录要搬运 16 MiB，有用的只有 4 MiB。在 SoA 中，`tag` 数组每条 cache line 装 16 个 `tag`，同样的扫描只搬运 4 MiB。独立的 `tag` 数组还让一次向量 load 取到 16 个 `tag`，不必从交错的记录中挑出字段。

AoS 适合按记录访问的代码，例如读出一条记录的全部字段再交给别的模块。SoA 适合跨记录批量处理一两个字段的代码。AoSoA 取两者之间：组大小等于向量宽度时，组内每个字段可以整块 load，一条记录的全部字段又落在同一组的少数几条 cache line 内。代价是下标计算多一次除法与取余（第 i 条记录在第 i / 16 组的槽位 i % 16），以及记录数不是组大小的倍数时最后一组的空槽，即 padding。

本章的任务是：给定记录 `struct Record { std::uint32_t tag; std::uint32_t value; }`，选出 `tag == t && value >= threshold` 的行号。这里两个字段都被读取，AoS 不会带进无用字段。下面的测量因此把"布局影响指令数"与"布局影响内存流量"两件事分开：本章的 AoS 与 SoA 读同样多的字节，测出的差别来自指令。

## 7.2 契约与标量参考

我们先写契约，因为两种原生实现都依赖其中的两条约定：行号用 `uint32_t` 表示，输出缓冲至少与输入一样长。

```cpp file=kernels.hpp
// select：把满足 tag == t 且 value >= threshold（无符号比较）的行号按递增顺序写到
// out[0..count)，返回 count。要求 rows.size() < 2^32（行号放得进 uint32_t），
// 且 out.size() >= rows.size()。实现可以写 out[0..rows.size()) 中任何位置，
// 返回后只有 out[0..count) 有定义。
```

行号选 `uint32_t` 而不选 `size_t`，是为了让 16 个行号恰好装进一个 512 位寄存器，与 16 个 32 位 tag 一一对应。代价是输入不能超过 2^32 - 1 条记录。输出用调用者提供的 `std::span` 而不直接返回 `std::vector`。若每次调用都新建 `std::vector`，`resize(n)` 会先分配并把 n 个元素清零，基准每次迭代都要多写 4n 字节。`kernels.hpp` 中的 `select_to_vector` 提供返回 `std::vector` 的形式：先 `resize` 到输入长度，调用后 `resize` 到实际个数。除保护页测试外，测试都通过它调用。

`out.size() >= rows.size()` 这条要求给了实现写入的余地。标量参考利用它去掉分支：

```cpp file=scalar.cpp
std::size_t select_aos_from(std::span<const Record> rows, std::size_t begin, std::uint32_t t,
                            std::uint32_t threshold, std::uint32_t *out) {
  std::size_t k = 0;
  for (std::size_t i = begin; i < rows.size(); ++i) {
    // 先写入再决定是否前进，被拒绝的行号会被下一次写入覆盖。
    // 用按位与而非 &&：&& 的短路求值会被编译成分支，选择率 50% 时频繁预测失败。
    out[k] = static_cast<std::uint32_t>(i);
    const unsigned tag_ok = rows[i].tag == t;
    const unsigned value_ok = rows[i].value >= threshold;
    k += tag_ok & value_ok;
  }
  return k;
}
```

循环每行都把行号写到 `out[k]`，只有命中时 `k` 才加一。未命中的行号留在 `out[k]`，下一行会覆盖它。写入位置 `k` 不超过已扫描的行数，所以全部写入落在 `out[0..rows.size())` 内。例如输入 `{{1,5},{2,9},{1,10}}`、`t = 1`、`threshold = 6` 时，三次写入依次是 `out[0] = 0`、`out[0] = 1`、`out[0] = 2`，只有最后一次让 `k` 变为 1，结果是 `{2}`。

`&` 与 `&&` 的选择影响性能。我们曾把条件写成 `rows[i].tag == t && rows[i].value >= threshold`，GCC 14.2 为短路求值生成了分支。在本机 n = 2^20、选择率 50% 的输入上，这个版本每次调用约 4.0 ms，按位与版本约 0.76 ms（测量条件见 7.6 节）。标量参考作为基准的对照组，必须先排除这种与布局无关的差异。

`select_aos_from` 从第 `begin` 行开始扫描并写出绝对行号，原生实现用它处理不足一块的尾部。`select_soa_from` 是 SoA 上的同一循环。`to_soa` 逐条把 `tag` 与 `value` 复制到两个数组，它的耗时就是 7.6 节的转换成本 C。

## 7.3 SoA 上的 AVX-512：比较、相与、compress

SoA 是最直接的情形：两个字段各自连续，一次 load 取 16 条记录的 tag，另一次取 16 个 value。选择的结果是一个 16 位 mask，第 5 章的 compress 把被选 lane 的行号紧凑地写出。下面的片段从循环开始，此前 `n` 是记录数，`tv` 与 `thv` 由 `_mm512_set1_epi32` 把 t 与 threshold 广播到 16 个 lane，`step` 的 16 个 lane 都是 16。

```cpp file=x86.cpp
  std::size_t i = 0, k = 0;
  for (; n - i >= 16; i += 16) {
    const __m512i tags = _mm512_loadu_si512(cols.tags.data() + i);
    const __m512i values = _mm512_loadu_si512(cols.values.data() + i);
    // 第二次比较以第一次的结果为 mask，只在 tag 命中的 lane 上比较，结果即两者之与。
    const __mmask16 hit =
        _mm512_mask_cmpge_epu32_mask(_mm512_cmpeq_epi32_mask(tags, tv), values, thv);
    // compress 只写 popcount(hit) 个元素，按 lane 顺序排列，行号因此递增。
    _mm512_mask_compressstoreu_epi32(out.data() + k, hit, rowid);
    k += static_cast<std::size_t>(std::popcount(static_cast<unsigned>(hit)));
    rowid = _mm512_add_epi32(rowid, step);
  }
  return k + select_soa_from(cols, i, t, threshold, out.data() + k);
```

`_mm512_cmpeq_epi32_mask` 比较 16 个 tag，得到 mask。`_mm512_mask_cmpge_epu32_mask(k1, a, b)` 只在 `k1` 为 1 的 lane 上比较 `a >= b`，其余 lane 的结果为 0，所以它一条指令完成"value 比较"与"两个 mask 相与"。写成两次独立比较再用 `&` 合并 mask 也正确。`epu32` 表示无符号比较。如果误用 `_mm512_cmpge_epi32_mask`，`value = 0x80000000` 会被解释为负数，测试 `Ch07.UnsignedThreshold` 检查这种情形。

`rowid` 的第 j 个 lane 存行号 `i + j`，每块加 16。`_mm512_mask_compressstoreu_epi32(p, k, v)` 把 `v` 中 `k` 为 1 的 lane 按 lane 顺序连续写到 `p`，未选中的 lane 不产生写入，也不会触发访存异常。例如某块 `i = 32`，`hit = 0x0005`（lane 0 与 lane 2），这条指令写出 `{32, 34}` 两个元素，`k` 增加 `popcount(0x0005) = 2`。写入位置不越界：每块写入后 `k <= i + 16 <= n`。

`std::popcount` 在 `target("avx512f")` 函数中编译为 `popcnt` 指令。GCC 把 AVX-512F 视为隐含 POPCNT，我们检查过生成的汇编。

## 7.4 AoS 上的 AVX-512：偶数 lane 与奇数 lane

AoS 输入不必先转换。一次 64 字节的 load 取 8 条记录，16 个 32 位 lane 交替存放 tag 与 value：lane 2j 是第 j 条记录的 tag，lane 2j+1 是它的 value。难点在于两种比较的结果落在不同奇偶的位上，要先对齐再相与。

```cpp file=x86.cpp
  // 8 条记录占 16 个 lane：lane 2j 是第 j 条的 tag，lane 2j+1 是它的 value。
  // 行号向量让 lane 2j 与 2j+1 都存 i + j，compress 时只会选中偶数 lane。
  __m512i rowid = _mm512_setr_epi32(0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7);
  std::size_t i = 0, k = 0;
  for (; n - i >= 8; i += 8) {
    const __m512i x = _mm512_loadu_si512(rows.data() + i);
    const unsigned tag_mask = _mm512_cmpeq_epi32_mask(x, tv);    // 只有偶数位有意义
    const unsigned value_mask = _mm512_cmpge_epu32_mask(x, thv); // 只有奇数位有意义
    // value 的结果右移一位对齐到同一记录的 tag 位，0x5555 丢掉奇数位上的无关比较。
    const auto hit = static_cast<__mmask16>(tag_mask & (value_mask >> 1) & 0x5555u);
    _mm512_mask_compressstoreu_epi32(out.data() + k, hit, rowid);
    k += static_cast<std::size_t>(std::popcount(static_cast<unsigned>(hit)));
    rowid = _mm512_add_epi32(rowid, step);
  }
  return k + select_aos_from(rows, i, t, threshold, out.data() + k);
```

两条比较都作用于全部 16 个 lane。`tag_mask` 的偶数位是 tag 比较的结果，奇数位是"value 是否等于 t"，没有意义。`value_mask` 的奇数位是 value 比较的结果，偶数位是"tag 是否 >= threshold"，同样没有意义。`value_mask >> 1` 把第 j 条记录的 value 结果从位 2j+1 移到位 2j，与它的 tag 结果对齐。`& 0x5555` 只保留偶数位。`step` 的 16 个 lane 都是 8，每块之后 `rowid` 前进 8 条记录。

一个手算例子：取 `t = 7`、`threshold = 3`，8 条记录为 `{7,3} {7,2} {3,7} {7,9} {0,7} {7,0} {2,7} {7,1}`。16 个 lane 是 `[7,3,7,2,3,7,7,9,0,7,7,0,2,7,7,1]`。`tag_mask = 0x6665`，`value_mask = 0x66F7`，`value_mask >> 1 = 0x337B`。两者相与得 `0x2261`，即位 0、5、6、9、13。其中位 5、9、13 是奇数位，来自"value 等于 7"与"相邻 tag 大于等于 3"的偶然组合，`& 0x5555` 把它们清掉，剩下 `0x0041`，即位 0 与位 6。它们对应第 0 条与第 3 条记录，与标量参考一致。

下面把这几个 mask 按二进制写出，从左到右是位 15 到位 0，每两位一组对应一条记录，组内右边一位（偶数位）来自 tag 所在的 lane，左边一位（奇数位）来自 value 所在的 lane。

```text
记录                      7  6  5  4  3  2  1  0
tag_mask         0x6665   01 10 01 10 01 10 01 01
value_mask       0x66F7   01 10 01 10 11 11 01 11
value_mask >> 1  0x337B   00 11 00 11 01 11 10 11
相与             0x2261   00 10 00 10 01 10 00 01
& 0x5555         0x0041   00 00 00 00 01 00 00 01
```

从表中可以逐组读出每条记录的结果。右移之后，每组的右边一位变成该记录的 value 比较结果，左边一位换成了下一条记录的 tag 与 threshold 的无关比较。`& 0x5555` 清掉每组的左边一位，剩下的 1 只出现在记录 0 与记录 3 的组中。

`hit` 只有偶数位可能为 1，而输出需要的是记录号 0..7。一种做法是用 BMI2 的 `_pext_u32(hit, 0x5555)` 把偶数位压成 8 位 mask，再对 8 个行号做 compress。我们改为构造 `rowid = {0,0,1,1,...,7,7}`：lane 2j 存的就是记录 j 的行号，16 位的 `hit` 可以直接交给 `_mm512_mask_compressstoreu_epi32`。这样省掉一条 `pext`，函数只需要 AVX-512F，也不必检测 BMI2。

另一种做法是先在寄存器里把 AoS 转成 SoA：读两块共 16 条记录，用两条 `_mm512_permutex2var_epi32` 分别收集 16 个 tag 与 16 个 value，之后与 7.3 节完全相同。它每 16 条记录多两条跨 lane permute，换来每 16 条记录只做一次 compress。本章保留奇偶 lane 版本，因为它直接展示了 AoS 在寄存器中的样子。这个版本每次 compress 只处理 8 条记录，7.6 节的测量显示它在缓存内的输入上比 SoA 版本慢。

## 7.5 NEON：LD2 在 load 时拆开 AoS

NEON 有结构化 load。`vld2q_u32(p)` 从 `p` 读 8 个 32 位数，把偶数位置的元素放进第一个寄存器，奇数位置的元素放进第二个寄存器。对 `Record` 数组，这正好是 4 个 tag 与 4 个 value。x86 需要在寄存器里处理的奇偶 lane，在 NEON 上由 load 指令完成。

```cpp file=neon.cpp
  for (; n - i >= 4; i += 4) {
    // LD2 按 2 元素结构读 4 条记录：val[0] 收到 4 个 tag，val[1] 收到 4 个 value。
    const uint32x4x2_t r = vld2q_u32(p + 2 * i);
    const uint32x4_t hit = vandq_u32(vceqq_u32(r.val[0], tv), vcgeq_u32(r.val[1], thv));
    k += emit4(bitmap4(hit), static_cast<std::uint32_t>(i), out.data() + k);
  }
  return k + select_aos_from(rows, i, t, threshold, out.data() + k);
```

片段中的 `p` 是把 `rows.data()` reinterpret 成 `const std::uint32_t *` 的指针，第 i 条记录从 `p + 2 * i` 开始，`tv` 与 `thv` 由 `vdupq_n_u32` 广播 t 与 threshold。`vceqq_u32` 与 `vcgeq_u32` 的结果是每 lane 全 1 或全 0 的向量，`vandq_u32` 把两者相与。之后要把向量形式的条件变成位置。NEON 没有 compress 指令，我们先提取 4 位位图，再逐位写出行号：

```cpp file=neon.cpp
// 比较结果每 lane 全 1 或全 0。与 {1,2,4,8} 相与后横向相加，得到 4 位位图。
unsigned bitmap4(uint32x4_t m) {
  static const std::uint32_t weights[4] = {1, 2, 4, 8};
  return vaddvq_u32(vandq_u32(m, vld1q_u32(weights)));
}

// 按位从低到高写出 base + 位号。每块至多 4 次迭代。
std::size_t emit4(unsigned bits, std::uint32_t base, std::uint32_t *out) {
  std::size_t k = 0;
  while (bits != 0) {
    out[k++] = base + static_cast<std::uint32_t>(std::countr_zero(bits));
    bits &= bits - 1;
  }
  return k;
}
```

用 7.4 节例子的前 4 条记录：`r.val[0] = [7,7,3,7]`，`r.val[1] = [3,2,7,9]`。tag 比较得 `[1,1,0,1]`（每个 1 代表全 1 的 lane），value 比较得 `[1,0,1,1]`，相与得 `[1,0,0,1]`。`bitmap4` 得 `1 + 8 = 9 = 0b1001`，`emit4` 写出 `{i+0, i+3}`。

`emit4` 的循环次数等于命中数，选择率 50% 时这个分支难以预测。第 5 章的查表 compress 可以改写成 32 位元素的版本替换 `emit4`：4 位位图只有 16 种，每行存一组 `vqtbl1q_u8` 的字节索引。本章保留逐位循环，因为本章的主题是 load 侧的布局。`select_soa_neon` 用两次 `vld1q_u32` 代替 `vld2q_u32`，其余相同。NEON 实现已在 qemu 下验证正确性，本章不给 NEON 的性能结论。

两种 ISA 的对照：NEON 的 LD2 / LD3 / LD4 在 load 时把 2、3、4 个字段的交错结构拆成独立寄存器，AoS 与 SoA 在寄存器中看起来一样。AVX-512 没有对应的结构化 load，AoS 输入要么接受奇偶交错的 lane 并在 mask 上对齐，要么用 permute 在寄存器中转置。

## 7.6 转换什么时候回本

布局转换本身要读写数据。设转换耗时 C，在原布局上处理一次耗时 A，在新布局上处理一次耗时 B，数据被处理 K 次。转换后总时间为 C + K·B，不转换为 K·A。转换严格划算的条件是

    C + K·B < K·A，即 K > C / (A − B)，前提是 A > B。

A <= B 时转换永远不回本。例如 C = 8 ms、A = 3 ms、B = 1 ms 时，条件为 8 + K < 3K，即 K > 4。K = 4 时两边都是 12 ms，只是持平，至少要 5 次才严格回本。这个不等式还没有计入转换后两份数据同时存在的内存占用，以及原数据更新时同步 SoA 副本的成本。

`bench.cpp` 测量这些量。数据由固定种子生成。选择率 1% 时 tag 命中 10%、value 命中 10%，选择率 50% 时分别为 70% 与 71%，乘积 49.7%。

下表是本机 Intel Xeon Gold 5418Y（Sapphire Rapids）上的结果，GCC 14.2 `-O3`，进程用 `taskset` 绑定在一个核上，Google Benchmark 每项重复 10 次取中位数。测量时机器上同时运行着其他基准。n = 4096 的原生实现在不同轮次间波动明显，表中给出 5 轮测量的范围，其余各项取最后一轮。

| 每次调用耗时 | n=4096, 1% | n=4096, 50% | n=2^20, 1% | n=2^20, 50% |
|---|---|---|---|---|
| AoS 标量 | 2.9 µs | 2.9 µs | 753 µs | 764 µs |
| AoS AVX-512（A） | 1.2–1.3 µs | 1.1–1.4 µs | 335 µs | 364 µs |
| SoA 标量 | 2.9 µs | 3.1 µs | 762 µs | 760 µs |
| SoA AVX-512（B） | 0.40–0.59 µs | 0.43–0.70 µs | 291 µs | 363 µs |
| `to_soa`（C） | 1.9 µs | 1.9 µs | 999 µs | 997 µs |
| `to_soa` + SoA AVX-512 | 2.3–2.5 µs | 2.5–2.6 µs | 1288 µs | 1360 µs |

表中要看的是三组对比：两个标量版本之间、两种规模下的两个原生版本之间，以及 C 与 A − B 之间。最后一行约等于 C + B，说明转换与选择的耗时可以分开相加。

两个标量版本耗时相同。本任务的两种布局读同样多的字节，标量循环每行的指令也相同。

n = 4096 时输入 32 KiB，装得进 48 KiB 的 L1 数据缓存。在同一轮测量中，SoA 原生版本比 AoS 原生版本快 1.8 到 3.2 倍。两者读同样多的字节，差别来自指令。每 16 条记录，AoS 版本做 2 次 load、4 次比较、2 次 compress，SoA 版本做 2 次 load、2 次比较、1 次 compress。

n = 2^20 时输入 8 MiB，超出 2 MiB 的 L2。两个原生版本的差距在 1% 选择率下缩小到约 15%，在 50% 选择率下几乎消失。

把表中数字代入回本条件。n = 4096、选择率 1% 时，C ≈ 1.9 µs。把同一轮测得的 A 与 B 配对相减，A − B 在 0.73 到 0.87 µs 之间，C / (A − B) 在 2.2 到 2.6 之间，所以至少重复 3 次。如果对照组是 AoS 标量版本（2.9 µs），转换加一次 SoA 原生选择（2.3 至 2.5 µs）在 K = 1 时就已更快，回本次数取决于拿什么作对照。

n = 2^20、选择率 1% 时，C ≈ 1000 µs，A − B ≈ 44 µs，K > 22.7，即至少 23 次。A 与 B 各有约 2% 的波动，A − B 在 30 至 58 µs 之间变化，对应的 C / (A − B) 在 17 到 33 之间。n = 2^20、选择率 50% 时 A 与 B 的差小于测量波动，转换不回本。

同一组数据还说明了转换的总流量。`to_soa` 读 8n 字节，写两个各 4n 字节的数组。`resize` 先把数组清零，所以实际写入 16n 字节，n = 2^20 时是读 8 MiB、写 16 MiB，而一次 select 只读 8 MiB 加写出命中的行号。转换的每行成本从 n = 4096 时的约 0.46 ns 升到 n = 2^20 时的约 0.95 ns，后者的工作集超出了 L2。如果原数据需要长期以 SoA 形式维护，C 只在建立时付一次，K 就是数据在整个生命周期中被扫描的次数。

## 7.7 gather 不能修复所有不连续访问

gather 按一个索引向量从内存的任意位置读出元素。`_mm512_i32gather_epi32(idx, base, 4)` 对每个 lane j 从字节地址 `base + idx[j] * 4` 读一个 32 位数，最后一个参数 4 是比例因子（scale），取元素的字节数时效果就是 `base[idx[j]]`。一条 intrinsic 代替 16 次标量 load。它缩短了源代码，但没有减少内存请求：16 个索引若落在 16 条不同的 cache line 上，硬件仍要取 16 条 cache line，若它们落在不同页上，还要做多次 TLB 查找。请求的条数由索引落在哪些 cache line 上决定，与用 gather 还是标量 load 发出它们无关。

第二个问题是地址依赖。若下一轮的索引来自本轮 load 的结果，例如沿链表或树向下走，每一轮 gather 都要等上一轮的数据返回才能计算地址。这条依赖链是串行的，向量宽度只决定每一轮同时走多少条独立的链。"访存不连续"与"地址依赖"是两个不同的问题：前者增加每次访问的请求数，后者让访问不能重叠。

有几种办法各针对其中一种问题，每一种都有额外成本。(i) 先按地址排序或分桶查询，使相邻查询落在同一 cache line，代价是排序本身。(ii) 同时处理多条独立查询，让多条依赖链重叠，代价是寄存器与状态管理。(iii) 对已知的未来地址提前预取，代价是预取指令和可能浪费的带宽。(iv) 改变元数据布局，例如把每个候选需要检查的字段放进连续的小数组，先在上面过滤，再只对少量候选做间接访问，代价是维护这份元数据。

基础 NEON 没有通用的 gather 与 scatter 指令。逐 lane 做标量 load 再用 `vsetq_lane_u32` 拼成向量，在语义上等价于 gather，但每个 lane 仍是一次独立的 load。可移植的设计通常采用上面的 (iv)：先在连续元数据上筛选，再访问少量候选，而不是在 NEON 上逐项模拟 x86 的 gather。

## 7.8 重复地址是正确性问题

histogram 对每个索引执行 `counts[idx[j]] += 1`。用 gather 与 scatter 向量化它看起来直接：一次 gather 读 16 个旧计数，加一，一次 scatter 写回。这个做法在同一块内出现重复索引时给出错误结果。

```cpp file=x86.cpp
  for (; n - j >= 16; j += 16) {
    const __m512i where = _mm512_loadu_si512(idx.data() + j);
    // 16 个 lane 各自读旧值、加一、写回。同一块内两个 lane 的索引相同时，
    // 它们读到同一个旧值，写回同一个新值，其中一次更新丢失。
    const __m512i old = _mm512_i32gather_epi32(where, counts.data(), 4);
    _mm512_i32scatter_epi32(counts.data(), where, _mm512_add_epi32(old, one), 4);
  }
  histogram_scalar(idx.subspan(j), counts);
```

设 lane 0 与 lane 1 的索引都是 2，`counts[2] = 7`。gather 让两个 lane 都读到 7，加一后两个 lane 都是 8，scatter 把 8 写到 `counts[2]` 两次，结果是 8。标量参考执行两次 `+= 1`，结果是 9。向量 store 不是原子累加，scatter 也只是 16 次普通写入。

Intel SDM 对 `VPSCATTERDD` 的规定是：只有写到重叠地址的那些写入之间保证顺序，顺序从源寄存器的低 lane 到高 lane，完全重叠的"较早"写入可以被跳过。所以重复地址上最后留下的是编号最高的 lane 的值。我们在本机上用 16 个 lane 写同一地址做过检查，留下的是 lane 15 的值。在 histogram 中，重复的 lane 写的是同一个值，写入顺序不改变结果，错误发生在更早的 gather：所有 lane 读到的都是这一块开始前的旧值。

给 scatter 加 mask 不能解决这个问题。mask 只决定哪些 lane 执行写入，两个 lane 都基于旧值 7 算出 8，无论写入一个还是两个，结果都是 8。正确的算法必须合并同一地址的多个贡献，或者让冲突的 lane 分批执行。

AVX-512CD 的 conflict detection 提供这种合并所需的信息。`_mm512_conflict_epi32(v)` 的 lane j 是一个位图，第 i 位（i < j）为 1 当且仅当 `v[i] == v[j]`。例如 `v = [2,2,5,2,...]` 时 lane 1 为 `0b1`，lane 3 为 `0b011`。它只报告哪些 lane 重复，不做累加、同步或原子更新。

算法仍要决定怎样消费这个位图，例如每轮只处理"前面没有未完成的重复 lane"的那些 lane，或者统计每个 lane 前面有几个重复并只让最后一个 lane 写回总和。练习 `histogram_conflict` 要求实现其中一种。其他办法包括每 lane 一份私有计数最后归并，以及在字母表很小时直接用向量比较计数。第 21 章比较这些方案。

## 测试

`test.cpp` 中的选择测试遍历 `select_aos_impls()` 与 `select_soa_impls()`，与 `select_aos_scalar` 对照：

- `SmallExample`：7.2 节手算的 3 条记录，以及 7.4 节的 8 条记录再加 2 条命中记录得到的 10 条记录，后 2 条落在 AVX-512 AoS 的标量尾部。10 条记录中第 2、6 行的 value 等于 t，第 2 行的 tag 等于 threshold，若 AoS 实现混用了奇偶 lane，结果会多出行号。
- `SelectMatchesScalar`：长度 0、1、3、4、5、7、8、9、15、16、17、31、32、33、1000、4099，分别跨过 NEON（4）、AVX-512 AoS（8）与 SoA（16）的块边界。数据分布有 5 种：tag 与 value 都取自 0..2 的小取值域、低选择率、约一半命中、全命中、无命中。
- `UnsignedThreshold`：value 与 threshold 取 0、1、0x7FFFFFFF、0x80000000、0xFFFFFFFE、0xFFFFFFFF，检查比较是无符号的，且 `>=` 包含相等。
- `GuardPage`：记录数组贴着一个保护页的末尾，输出缓冲恰好 n 个元素，贴着另一个保护页的末尾，n 从 0 到 40。任何越过输入末尾的 load 或越过 `out[n-1]` 的写入都会触发 SIGSEGV。

`GatherScatterLosesDuplicates` 是一个反例测试。它构造一整块 16 个索引，lane 0 与 lane 1 都是 2，其余 lane 是互不相同的 3..16，并令 `counts[2] = 7`。测试断言标量参考得到 9，而 `histogram_gather_scatter_avx512` 得到 8，不重复的索引各得 1。第二个输入是 16 个相同的索引，测试断言 16 次更新只剩 1 次。测试故意断言错误值：它把 7.8 节的论断变成可执行的检查。如果有人把这个函数改成正确算法，或者硬件语义与本章描述不符，测试就会失败，正文需要随之修改。索引必须凑满 16 个，因为不足一块的输入走标量尾部，不会暴露错误。

## 练习

#### 练习 `select_aosoa`（推荐）

`kernels.hpp` 定义了 AoSoA 布局：`RecordGroup` 含 `tags[16]` 与 `values[16]`，`AoSoA` 含若干组和记录条数 `size`。在 `exercises.cpp` 中实现 `to_aosoa`、`select_aosoa_scalar` 与本机的原生版本（`select_aosoa_avx512` 或 `select_aosoa_neon`）。`to_aosoa` 把第 i 条记录放在 `groups[i / 16]` 的槽位 `i % 16`，select 的契约与 7.2 节相同。最后一组的空槽内容不确定，测试会把它们填成必然命中的记录。AVX-512 版本可以对每组做整块 load，再用 `(1u << rest) - 1` 形式的 mask 排除空槽，这一点与 SoA 版本的标量尾部不同：AoSoA 的 padding 保证整块 load 不越界。完成后 `Ch07Exercise.SelectAosoa` 会从 skipped 变为实际检查。

#### 练习 `histogram_conflict`（延伸）

在 `exercises.cpp` 中实现 `histogram_conflict_avx512`，在重复索引上也给出正确结果。一种做法：对每块计算 `conf = _mm512_conflict_epi32(where)`，维护"尚未处理"的 lane 集合 `pending`，每轮选出 `(conf & pending) == 0` 的 lane，也就是前面没有尚未处理的同索引 lane 的那些 lane，只对它们做带 mask 的 gather、加一、scatter，再从 `pending` 中去掉。

`conf` 是向量而 `pending` 是 16 位 mask，可以把 `pending` 用 `_mm512_set1_epi32` 广播成向量 `p`，再用 `_mm512_mask_testn_epi32_mask(pending, conf, p)` 一次算出这一轮的 lane。带 mask 的 gather 与 scatter 是 `_mm512_mask_i32gather_epi32` 与 `_mm512_mask_i32scatter_epi32`。每轮至少处理 `pending` 中编号最小的 lane，所以循环一定结束。手算 16 个 lane 都是同一索引时需要几轮。另一种做法是每个 lane 一份私有计数表，最后把 16 份表相加。

测试 `Ch07Exercise.HistogramConflict` 用 1、3、17、1000 个桶与标量 histogram 对照，桶少时几乎每块都有重复。该测试只在支持 AVX-512CD 的 x86 上运行。

#### 练习 `payback`（思考）

C = 9 ms、A = 2.5 ms、B = 1 ms 时，至少重复几次才能严格回本，K 等于几时两种方案持平。若 A 与 B 各有 ±0.1 ms 的测量误差，最少回本次数在什么范围内变化。

#### 练习 `scatter_mask`（思考）

为什么给 scatter 增加 mask 不能解决重复地址的累加。用 `idx = [2,2]`、`counts[2] = 7` 写出两种 mask（只写 lane 0、两个 lane 都写）下 scatter 之后 `counts[2]` 的值。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 广播常量 | `_mm512_set1_epi32` | `vdupq_n_u32` |
| 连续 load | `_mm512_loadu_si512` | `vld1q_u32` |
| 拆分 2 字段结构的 load | 无，在 mask 上对齐奇偶 lane，或用 `_mm512_permutex2var_epi32` | `vld2q_u32` |
| 相等比较 | `_mm512_cmpeq_epi32_mask` | `vceqq_u32` |
| 无符号 `>=` | `_mm512_cmpge_epu32_mask`、`_mm512_mask_cmpge_epu32_mask` | `vcgeq_u32` |
| 条件转为位图 | 比较结果已是 mask | `vandq_u32` + `vaddvq_u32` |
| 写出被选元素 | `_mm512_mask_compressstoreu_epi32` | 无，逐位循环或查表 |
| gather / scatter | `_mm512_i32gather_epi32` / `_mm512_i32scatter_epi32` | 无 |
| 重复检测 | `_mm512_conflict_epi32`（AVX-512CD） | 无 |

表中"无"的各行说明了本章两种 ISA 的分工：NEON 在 load 侧处理交错结构，AVX-512 在写出与间接访问侧提供专用指令。

## 延伸阅读

- [VPSCATTERDD 指令说明](https://www.felixcloutier.com/x86/vpscatterdd:vpscatterdq:vpscatterqd:vpscatterqq)：Intel SDM 条目的整理版。读 Description 中关于重叠地址写入顺序和 mask 清零的段落。
- [VPCONFLICTD 指令说明](https://www.felixcloutier.com/x86/vpconflictd:vpconflictq)：conflict detection 的逐 lane 定义。
- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html)：查本章 compress、gather、scatter 与 conflict intrinsic 所需的扩展。
- [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：查 `vld2q_u32` 及 `vld3q` / `vld4q` 系列的元素排列。
- Orestis Polychroniou, Arun Raghavan, Kenneth A. Ross. *Rethinking SIMD Vectorization for In-Memory Databases*. SIGMOD 2015：用 AVX-512 风格的 gather、scatter 与 compress 实现选择扫描、哈希表和分区，讨论 scatter 冲突的处理。
