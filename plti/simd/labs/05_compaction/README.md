# 第 5 章 · Compress、expand 与变长输出

前几章的输出与输入一样长：第 i 个输入决定第 i 个输出。filter 打破了这一点，输出个数取决于数据，每个保留元素的输出位置取决于它前面保留了多少个元素。本章实现 `filter_bytes`，它稳定地保留不小于阈值的字节。我们先从标量循环推导出输出偏移，再用 AVX-512 VBMI2 的硬件 compress 与 NEON 的查表 compress 实现它。两种实现都用完整宽度的 store 写输出，本章的核心是证明这种 store 不越过契约允许的范围，原地调用时也不覆盖尚未读取的输入。

先修：第 2 章（mask）、第 3 章（shuffle）、第 4 章（分类）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、声明、`*_impls()` 列表、NEON 压缩表 |
| `scalar.cpp` | 标量参考实现与尾部续算 `filter_continue` |
| `x86.cpp` | AVX-512 VBMI2 实现 |
| `neon.cpp` | NEON 查表实现 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 穷举选择、长度、原地、哨兵与保护页测试 |
| `bench.cpp` | 不同选择率与分布下的基准 |

```sh
cmake --build --preset release && ./build/release/labs/05_compaction/ch05_test
./build/release/labs/05_compaction/ch05_bench
```

## 5.1 契约：输出长度依赖数据

变长输出的契约要回答三个问题：结果放在哪里，输出缓冲至少要多大，结果之外的字节能否被写。本章的回答如下。

```cpp file=kernels.hpp
// 稳定保留 in[i] >= threshold 的字节，返回保留的个数 k，结果在 out[0..k)。
// 要求 out.size() >= in.size()，out 与 in 相同（原地）或完全不重叠。
// 实现可以把 out[k..in.size()) 当作暂存区写入任意内容，绝不写 out[in.size()..)。
using FilterFn = std::size_t(Bytes in, MutableBytes out, std::uint8_t threshold);
```

契约把 `out` 分成三段。`out[0..k)` 是结果，按输入顺序排列，这就是"稳定"的含义。`out[k..in.size())` 是暂存区，返回后内容不确定。`out[in.size()..)` 不属于这次调用，实现不得写入。调用者因此要按输入长度准备输出缓冲，即使结果通常短得多。

例如 `in = {5, 200, 7, 130}`、`threshold = 128` 时，返回 `k = 2`，`out[0..2) = {200, 130}`。`out[2]` 与 `out[3]` 可能是任意值。如果 `out` 有 10 个字节，`out[4..10)` 保持调用前的内容。下表按三段列出这个例子。

| 段 | 本例下标 | 返回后的内容 | 实现能否写 |
|---|---|---|---|
| 结果 `out[0..k)` | 0、1 | 200、130 | 能 |
| 暂存区 `out[k..in.size())` | 2、3 | 不确定 | 能 |
| `out[in.size()..)` | 4 至 9 | 调用前的内容 | 不能 |

从表中可以看出，实现可写的范围 `out[0..in.size())` 只由输入长度决定，与结果个数 k 无关。

暂存区是一个设计选择。它允许实现每块写满一个向量宽度，再由下一块覆盖多写的部分（5.3 节）。另一种契约只允许写 `out[0..k)`，`out` 可以只有 k 个字节。这种严格契约对调用者更方便，但每块都要按有效长度写出。它是练习 `filter_bytes_exact`。

## 5.2 标量 filter 与 exclusive scan

标量 filter 只有一行逻辑：保留时写到 `out[j]` 并让 `j` 加 1。本节把 `j` 的取值写成数学定义，后面的向量实现都从这个定义出发。

设 `k[i]` 为 1 当且仅当 `in[i]` 被保留。元素 i 的输出偏移是 `k` 的 exclusive scan，即不含自身的前缀和（prefix sum）：`r[i] = k[0] + ... + k[i-1]`。总输出数是全部 `k[i]` 之和。以输入 A B C D E F G H、选择位 1 0 1 1 0 0 1 0 为例，`r = 0 1 1 2 3 3 3 4`。被选元素 A、C、D、G 的偏移分别是 0、1、2、3，输出为 A C D G，总数 4。

```cpp file=scalar.cpp
std::size_t filter_continue(Bytes in, MutableBytes out, std::size_t i, std::size_t j,
                            std::uint8_t threshold) {
  for (; i < in.size(); ++i) {
    // 先读 in[i] 再写 out[j]，且 j <= i，所以原地调用不会覆盖尚未读取的输入。
    const std::uint8_t x = in[i];
    if (x >= threshold) {
      out[j++] = x;
    }
  }
  return j;
}

std::size_t filter_bytes_scalar(Bytes in, MutableBytes out, std::uint8_t threshold) {
  return filter_continue(in, out, 0, 0, threshold);
}
```

循环处理到位置 i 时，`j` 恰好等于 `r[i]`。`r[i]` 最多数到 i 个元素，所以 `j <= i` 始终成立。原地调用时 `out[j]` 与 `in[j]` 是同一个字节，`j <= i` 意味着写入位置不在读位置之后。写入的字节要么是刚读出的 `in[i]` 本身（`j == i`），要么是已经处理过的位置。

`filter_continue` 从任意满足 `j <= i` 的 `(i, j)` 继续执行，SIMD 实现用它处理尾部。尾部不能写成 `filter_bytes_scalar(in.subspan(i), out.subspan(j), t)`。原地调用且 `j < i` 时，这两个子视图部分重叠，超出了"相同或完全不重叠"的契约。标量参考逐个写出保留字节，只写 `out[0..k)`，所以它同时满足本章契约与严格契约。

标量代码也可以利用暂存区。下面的伪代码去掉了分支：

```
for i in [0, n):
    out[j] = in[i]          // 无条件写，j <= i < n，落在 [0, n) 内
    j += (in[i] >= t)       // 未保留时 j 不变，下一次写覆盖它
```

未被保留的字节写到 `out[j]` 后被下一次写覆盖，最后一个未保留字节可能留在 `out[k]`。这个写入在暂存区内，因为 `j <= i < n`。我们不把它用作参考实现，因为参考实现应当一眼可证，而带分支的版本写入范围更小。

## 5.3 块级推导：完整宽度 store 为什么安全

向量实现每次处理一个宽度为 W 字节的块。块内先算出 W 个选择位，再把被选元素按原顺序移到寄存器低端，这一步叫 compress。随后把整个寄存器存到 `out + j`，并让 `j` 增加本块的 popcount。寄存器中只有前 popcount 个 lane 有效，store 却写满 W 字节。本节证明这样写不越界。

设处理到输入块起点 i 时已输出 j 个元素。不变量是 `j <= i`。开始时 `i = j = 0`。处理一块后 `i' = i + W`、`j' = j + cnt`，其中 `cnt <= W`，所以 `j' <= i'`。直观地说，每读入 W 个字节最多产出 W 个结果，写位置 j 因此不会超过读位置 i。由此 store 的写入范围满足

```
[j, j + W) ⊆ [0, i + W) ⊆ [0, n)
```

第一个包含关系来自 `j <= i`。第二个来自循环条件：只有当前块 `[i, i + W)` 完整位于输入内时才走向量路径，即 `i + W <= n`。尾部由 `filter_continue` 处理，它写 `out[j]` 时 `j <= i < n`。所以整个调用不写 `out[n..)`，`n` 即 `in.size()`。

原地调用用同一个包含关系。`[j, j + W)` 落在 `[0, i + W)` 内，这一段由两部分组成：`[0, i)` 是已消费的输入，`[i, i + W)` 是当前块，已经整体读入寄存器。位置 `i + W` 及之后的输入没有被写。所以每次 store 只覆盖不再需要的字节。

取 W = 8，输入 16 个字节 A..P，阈值使第一块的选择位为 1 0 1 1 0 0 1 0，第二块全选。

| 块 | i | j（处理前） | cnt | store 写入 | 写入内容 | j（处理后） |
|---|---|---|---|---|---|---|
| A..H | 0 | 0 | 4 | `out[0..8)` | A C D G 0 0 0 0 | 4 |
| I..P | 8 | 4 | 8 | `out[4..12)` | I J K L M N O P | 12 |

第一块的 store 多写了 `out[4..8)` 四个零，第二块从 `out + 4` 开始覆盖它们，下一块的基址增加 4 正是这个效果。第二块写入 `[4, 12) ⊆ [0, 16)`。原地调用时它覆盖 `in[4..12)`，其中 E..H 已经处理过，I..L 已经在寄存器中，`in[12..16)` 没有被写。结果 `out[0..12)` 是 A C D G I J K L M N O P，`k = 12`，`out[12..16)` 是暂存区。

证明依赖 `out.size() >= in.size()`，不依赖分配器的行为。`new` 或 `malloc` 常常向上取整分配大小，但多出的字节不属于这个对象。ASan 把越过对象末尾的写报告为错误，贴在页尾的缓冲会触发段错误。`out` 也可能是一个大缓冲的切片，`out[n..)` 是调用者仍在使用的数据。测试中的哨兵字节检查的就是最后这种情形。

完整 store 在严格契约下不安全。严格契约只允许写 `out[0..k)`，`out` 可以恰好有 k 个字节。还用 A..H 的例子，n = 8、k = 4。完整 store 写 `out[0..8)`，比 `out` 的末尾多出 4 个字节。避免这种越界写有三类做法：(i) 只写有效 lane 的 masked store 或 compress store，(ii) 存到局部数组再复制有效长度，(iii) 放宽契约，明确规定输出 padding 并由调用者保证容量。前两类满足严格契约。本章契约属于第 (iii) 类，padding 的上界是 `in.size()`。

## 5.4 AVX-512：硬件 compress

AVX-512F 提供 32 位与 64 位元素的 compress（`vpcompressd`、`vpcompressq`），字节与 16 位元素的 compress（`vpcompressb`、`vpcompressw`）属于 AVX-512 VBMI2。我们按字节过滤，所以需要 VBMI2。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw,avx512vbmi2"))) std::size_t
filter_bytes_avx512(Bytes in, MutableBytes out, std::uint8_t threshold) {
  const std::size_t n = in.size();
  const __m512i t = _mm512_set1_epi8(static_cast<char>(threshold));
  std::size_t i = 0;
  std::size_t j = 0; // 不变量：j <= i
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(in.data() + i);
    const __mmask64 keep = _mm512_cmpge_epu8_mask(x, t);
    // 被选字节按原顺序移到低端，其余 lane 置零（zero-masking）。
    const __m512i packed = _mm512_maskz_compress_epi8(keep, x);
    // 写入 [j, j + 64) ⊆ [0, i + 64) ⊆ [0, n)：不越过 in.size()，原地时只覆盖已读入的字节。
    _mm512_storeu_si512(out.data() + j, packed);
    j += static_cast<std::size_t>(std::popcount(keep));
  }
  return filter_continue(in, out, i, j, threshold);
}
```

每块 64 字节。`_mm512_cmpge_epu8_mask` 做无符号比较，得到 64 位选择 mask，bit l 对应 lane l。`_mm512_maskz_compress_epi8(keep, x)` 把 `keep` 中置位的 lane 按 lane 编号升序放到结果的 lane 0、1、2……，其余 lane 置零。`_mm512_storeu_si512` 写满 64 字节，`std::popcount(keep)` 给出本块的 cnt。GCC 14 对这个 target 把 `std::popcount` 编译为一条 `popcnt`。`kernels.hpp` 中的 `filter_bytes_impls()` 用 `cpu::avx512vbmi2()` 检查 F、BW 与 VBMI2 三项扩展后才加入这个实现。

具体数值：若某块 lane 0..7 是 A..H，选择位同 5.2 节，其余 56 个 lane 都未被选，则 `keep = 0x4D`。选择位按 lane 0 到 7 读作 1 0 1 1 0 0 1 0，写成二进制时 lane 0 在最右边，即 `0100 1101`。`packed` 的前 4 个 lane 是 A C D G，其余 60 个 lane 是 0，`j` 增加 4。

VBMI2 还有一个内存目标的形式 `_mm512_mask_compressstoreu_epi8(p, keep, x)`，它只写 popcount 个字节，满足严格契约。我们不在主实现中用它，原因有两个：(i) 本章契约允许暂存区，完整 store 已经安全，(ii) uops.info 的测量表显示，在 Intel Ice Lake 至 Emerald Rapids 与 AMD Zen 4 上，内存目标形式被拆成比寄存器形式更多的 μop，吞吐量也更低，Zen 4 上的差距最大。我们没有在本机测量这两种形式的差别。它适合用在练习 `filter_bytes_exact` 中。

## 5.5 NEON：查表 compress

NEON 没有字节 compress 指令。我们用查表（lookup table）代替。每 8 个字节的选择位组成一个 0..255 的位图（bitmap），以它为下标取出一行 shuffle 索引，再用 `vtbl1_u8` 按索引重排。表在编译期生成。

```cpp file=kernels.hpp
// NEON 软件 compress 的查找表，256 行 x 8 字节 = 2 KiB。第 m 行的前 popcount(m) 项
// 是 m 中置位的位置（升序），其余项为 0xFF。0xFF >= 8，vtbl1_u8 对它输出 0。
using CompressRow = std::array<std::uint8_t, 8>;
constexpr std::array<CompressRow, 256> make_compress_table() {
  std::array<CompressRow, 256> table{};
  for (unsigned m = 0; m < 256; ++m) {
    unsigned k = 0;
    for (unsigned b = 0; b < 8; ++b) {
      if ((m >> b) & 1) {
        table[m][k++] = static_cast<std::uint8_t>(b);
      }
    }
    for (; k < 8; ++k) {
      table[m][k] = 0xFF;
    }
  }
  return table;
}
inline constexpr std::array<CompressRow, 256> compress_table = make_compress_table();
```

对每个位图 m，生成器从低位到高位扫描，把置位的位置依次填入该行，其余项填 `0xFF`。`vtbl1_u8(x, idx)` 的第 q 个输出是 `x[idx[q]]`，`idx[q] >= 8` 时输出 0。A..H 的位图是 `0x4D`，对应行是 `{0, 2, 3, 6, 0xFF, 0xFF, 0xFF, 0xFF}`，查表结果是 A C D G 0 0 0 0。下表再列出几行，`x` 仍是 A..H。

| m | 二进制（bit 7 到 bit 0） | 第 m 行 | `vtbl1_u8(x, 行)` |
|---|---|---|---|
| `0x00` | `0000 0000` | `FF FF FF FF FF FF FF FF` | 0 0 0 0 0 0 0 0 |
| `0x01` | `0000 0001` | `00 FF FF FF FF FF FF FF` | A 0 0 0 0 0 0 0 |
| `0x4D` | `0100 1101` | `00 02 03 06 FF FF FF FF` | A C D G 0 0 0 0 |
| `0x80` | `1000 0000` | `07 FF FF FF FF FF FF FF` | H 0 0 0 0 0 0 0 |
| `0xFF` | `1111 1111` | `00 01 02 03 04 05 06 07` | A B C D E F G H |

从表中可以看出，第 m 行的有效项个数等于 popcount(m)，`0xFF` 行是恒等排列。`test.cpp` 用 `static_assert` 检查这五行，并用标量模拟 `vtbl1_u8` 验证全部 256 行，所以在 x86 上也能检查这张表。

越界值选 `0xFF` 而不选 8，是因为 `0xFF` 的最高位也为 1。x86 的 `vpshufb` 对最高位为 1 的索引输出 0，同一张表因此也能在 SSE 或 AVX2 上使用。两个 ISA 的置零规则不同：`vtbl` 看索引是否越界，`vpshufb` 看最高位。共用一张表时要同时满足两者。

表占 256 × 8 = 2048 字节，即 32 条 64 字节的 cache line。随机选择会访问到大部分行，表与数据争用 L1 数据缓存。连续成段选择主要访问 `0x00` 与 `0xFF` 两行。16 个字节直接查表需要 65536 行，每行 16 字节，共 1 MiB，比常见的 L1 数据缓存大一个数量级以上。所以我们把 16 字节块拆成两个 8 字节的半块。

选择位图由比较结果得到。`vcgeq_u8` 对每个 lane 给出 `0xFF` 或 `0x00`。与权重 `{1, 2, 4, ..., 128}` 相与后，被选 lane 留下各自的权重，`vaddv_u8` 把 8 个 lane 横向相加。A..H 的例子中相与得到 1 0 4 8 0 0 64 0，和为 77，即 `0x4D`。8 个权重是不同的 2 的幂，和至多 255，不会回绕。代码中的 `bit_weights` 把这 8 个权重重复两次，16 个 lane 的低 8 个与高 8 个各自得到一个 0..255 的位图。

```cpp file=neon.cpp
std::size_t filter_bytes_neon(Bytes in, MutableBytes out, std::uint8_t threshold) {
  const std::size_t n = in.size();
  const uint8x16_t t = vdupq_n_u8(threshold);
  const uint8x16_t weights = vld1q_u8(bit_weights);
  std::size_t i = 0;
  std::size_t j = 0; // 不变量：j <= i
  for (; n - i >= 16; i += 16) {
    const uint8x16_t x = vld1q_u8(in.data() + i);
    const uint8x16_t bits = vandq_u8(vcgeq_u8(x, t), weights);
    const unsigned lo = vaddv_u8(vget_low_u8(bits));
    const unsigned hi = vaddv_u8(vget_high_u8(bits));
    // 低半：写入 [j, j + 8) ⊆ [0, i + 8)。
    const uint8x8_t lo_packed = vtbl1_u8(vget_low_u8(x), vld1_u8(compress_table[lo].data()));
    vst1_u8(out.data() + j, lo_packed);
    j += static_cast<std::size_t>(std::popcount(lo));
    // 高半接在低半的输出之后：此时 j <= i + 8，写入 [j, j + 8) ⊆ [0, i + 16)。
    const uint8x8_t hi_packed = vtbl1_u8(vget_high_u8(x), vld1_u8(compress_table[hi].data()));
    vst1_u8(out.data() + j, hi_packed);
    j += static_cast<std::size_t>(std::popcount(hi));
  }
  return filter_continue(in, out, i, j, threshold);
}
```

每次迭代读入 16 字节，比较一次，再分两个半块查表和写出。`vget_low_u8` 与 `vget_high_u8` 分别取出 16 字节向量的低 8 字节（lane 0..7）与高 8 字节（lane 8..15），`lo` 与 `hi` 是两个半块的选择位图。低半块写到 `out + j`，高半块写到 `out + j + cnt_lo`，其中 `cnt_lo = popcount(lo)` 是低半块保留的个数。这个连接方式与 5.3 节两块的例子相同，高半块覆盖低半块多写的零。安全性按半块套用 5.3 节的推导，取 W = 8。低半块写入 `[j, j + 8) ⊆ [0, i + 8)`，之后 `j <= i + 8`，高半块写入 `[j, j + 8) ⊆ [0, i + 16)`。循环条件保证 `i + 16 <= n`。原地调用时，两个 store 都发生在整个 16 字节块读入 `x` 之后。

两个实现的结构对照如下：

| | AVX-512 VBMI2 | NEON |
|---|---|---|
| 每块 | 64 字节，一次 compress | 16 字节，两个 8 字节半块 |
| 选择位 | 比较直接产生 `__mmask64` | `vcgeq_u8`、与权重相与、`vaddv_u8` |
| 重排 | `vpcompressb` | 查 2 KiB 表后 `vtbl1_u8` |
| 写出 | 一次 64 字节 store | 两次 8 字节 store |

从表中可以看出，NEON 每 8 个输入字节付出一次表读取、一次 TBL 和一次 store，AVX-512 每 64 个字节付出一次 compress 和一次 store。

## 5.6 输出指针的跨块依赖

两个实现中，下一块的 store 地址是 `out + j`，`j` 依赖上一块的 popcount。这构成循环携带依赖：`out_next = out + count`。循环携带依赖指一次迭代要用到上一次迭代算出的值。这里每块在链上只有一次加法 `j += cnt`，`cnt` 由本块的 mask 算出，不依赖 `j`。各块的 load、比较和 compress 互不依赖，可以重叠执行，只有 `j` 的累加是串行的。

如果多个块的计数能提前算出，可以对这些计数做一次 exclusive scan，同时得到多个块的输出起点。例如四块的计数为 4、8、0、5 时，起点是 j、j + 4、j + 12、j + 12，四个 store 的地址不再互相等待。这是 5.2 节的 prefix sum 在块粒度上的再次出现。

输出很稀疏时有另一种做法：用 SIMD 算出 mask，再用 `tzcnt` 逐个取出置位的位置，标量地写出被选字节。它的标量写出次数等于保留个数。全选、全不选的块也可以走快路径：mask 为 0 时跳过 store，mask 全 1 时直接复制。每增加一个分支都要在目标数据分布上测量，因为分支本身在随机分布下会被误预测。

## 5.7 基准

`bench.cpp` 对每个实现测 16 组参数：随机选择在 n = 4096 与 n = 1 MiB 下取选择率 0%、1%、10%、50%、90%、100%，连续成段选择在 n = 4096 下取 1%、10%、50%、90%。成段选择中选择段与非选择段交替，一对段平均 256 字节。0% 与 100% 时两种分布相同，所以不重复测。

下表在本机 Intel Xeon Gold 5418Y（Sapphire Rapids）上测得，GCC 14.2 Release 构建，Google Benchmark 每组重复 10 次取中位数，进程绑定在一个核上。测量时机器上有其他负载，两轮测量的中位数相差不超过 6%，表中是第一轮的数字。

| 选择率 | 4096 scalar (ns) | 4096 avx512 (ns) | 比值 | 1 MiB scalar (µs) | 1 MiB avx512 (µs) | 比值 |
|---|---|---|---|---|---|---|
| 0% | 3330 | 75.7 | 44 | 1118 | 21.6 | 52 |
| 1% | 3484 | 76.0 | 46 | 927 | 23.6 | 39 |
| 10% | 3503 | 75.9 | 46 | 2247 | 28.7 | 78 |
| 50% | 4557 | 77.8 | 59 | 5099 | 55.9 | 91 |
| 90% | 1969 | 75.7 | 26 | 1952 | 50.0 | 39 |
| 100% | 1483 | 75.9 | 20 | 380 | 58.0 | 6.6 |

从表中可以读出三个趋势。(i) 在 n = 4096 时，AVX-512 的耗时与选择率无关，成段选择的四组也在 75.8 至 76.1 ns 之间。它的循环没有依赖数据的分支。(ii) 标量版本在 1 MiB 随机输入、50% 选择率时最慢，每字节约 4.9 ns，是 100% 时的 13 倍。`perf stat` 显示这一组有 24% 的分支被误预测。

(iii) AVX-512 在 1 MiB 时，100% 的耗时是 0% 的 2.7 倍。0% 时 `j` 始终为 0，所有 store 落在同一条 cache line。100% 时 store 扫过整个 1 MiB 输出，输入与输出合计 2 MiB，等于本机每核 L2 的容量。`perf stat` 显示 100% 时 L2 未命中数高出一个数量级以上。

n = 4096 一列的标量数字偏低。基准反复处理同一个 4096 字节的输入，分支预测器记住了它的选择模式。50% 随机选择时，`perf stat` 测得的分支误预测率在 n = 4096 时是 0.01%，在 1 MiB 时是 24%。所以这一列低估了标量版本在新数据上的耗时，测短输入需要在多个不同的输入之间轮换。误预测率这么低，这一列中标量耗时随选择率的变化（50% 比 100% 慢约 3 倍）就不能用分支误预测解释。本章没有查明它的原因，读者可以用 `perf stat` 继续追查。

## 测试

`test.cpp` 中每个测试遍历 `filter_bytes_impls()`，与标量参考或测试内的参考结果对照。

- `Ch05.CompressTableModel` 在任何平台上用标量模拟 `vtbl1_u8`，验证压缩表的全部 256 行。
- `Ch05.AllSelections16` 穷举 16 元素的全部 65536 种选择。输入长 64 字节，第 q 个 16 字节段的选择位是 `m ^ mix[q]`，m 取遍 0..65535 时每段都取遍全部选择，AVX-512 的一个完整块与 NEON 的四个块都被覆盖。被选 lane l 的值是 128 + l，未选的是 l，64 个值互不相同，输出顺序错误会被发现。测试同时检查原地调用与 `out[64..80)` 的哨兵字节。
- `Ch05.LengthsThresholdsInPlace` 取长度 0..129 以及 1000、4099，阈值 0、1、128、255。阈值 0 保留全部字节，255 只保留 `0xFF`。输出缓冲比输入长 32 字节，检查 `out[in.size()..)` 的哨兵不变。
- `Ch05.RunsOfSelection` 用交替的选择段与非选择段，使大量块的 mask 全 0 或全 1。
- `Ch05.GuardPage` 让 `in` 与 `out` 都贴着保护页，`out` 恰好 `in.size()` 字节。阈值 0 时 `j == i`，最后一个完整块的 store 恰好写到 `out` 的末尾，任何多写一个字节都会触发段错误。

```sh
./build/release/labs/05_compaction/ch05_test --gtest_filter='Ch05.*'
```

NEON 实现已在 qemu 下验证正确性。qemu 的运行时间不反映任何真实 CPU 的性能。

## 练习

#### 练习 `filter_bytes_exact`（推荐）

在 `exercises.cpp` 中实现 `filter_bytes_exact_avx512` 或 `filter_bytes_exact_neon`。结果与 `filter_bytes` 相同，但只写 `out[0..k)`，`out` 可以恰好只有 k 个字节。AVX-512 可以在 compress 后用 `_mm512_mask_storeu_epi8(out + j, low, packed)`，其中 `low` 的低 cnt 位为 1。`cnt == 64` 时 `(1ull << cnt) - 1` 是未定义行为，要单独处理。也可以直接用 `_mm512_mask_compressstoreu_epi8`。NEON 可以先把 8 字节结果存到局部数组，再 `memcpy` 有效的 cnt 个字节。测试 `Ch05Exercise.FilterExact` 把输出放在保护页末端且容量恰好为 k，再检查容量更大时 `out[k..)` 不变，原地调用时 `out[k..n)` 仍是原输入。完成后想一想：masked store 的被屏蔽 lane 越过页边界时为什么不触发段错误。

#### 练习 `expand_bytes`（实践）

实现 `expand_bytes_scalar` 与本机的 `expand_bytes_avx512` 或 `expand_bytes_neon`，签名是 `kernels.hpp` 中的 `ExpandFn`。expand 是 compress 的逆操作：位图的第 i 位为 1 时 `out[i]` 取下一个紧凑输入，为 0 时 `out[i] = 0`。位图以 `std::span<const std::uint64_t>` 传入，第 i 位是 `bitmap[i / 64]` 的 bit `i % 64`，`out.size()` 及之后的位被忽略。函数返回读取的紧凑输入个数，即位图在 `[0, out.size())` 中的置位数。例如紧凑输入 A C D G 与位图 `0x4D` 展开为 A 0 C D 0 0 G 0。AVX-512 用 `_mm512_maskz_expand_epi8`。读输入时会遇到与 5.3 节对称的问题：从 `in + j` 读满 64 字节可能越过 `in` 的末尾，因为 `in` 可能只有 popcount 个字节。可以改用 `_mm512_maskz_expandloadu_epi8`，或在剩余输入不足时先复制到局部数组。测试 `Ch05Exercise.ExpandBytes` 让 `in` 恰好 k 个字节并贴着保护页。

#### 练习 `selection_count`（思考）

一个 16 元素的查表压缩器有多少种布尔选择，能否穷举测试。8 元素呢。说明为什么穷举选择时源值必须互不相同，只用相同的值会漏掉哪一类错误。

答案：16 元素有 2^16 = 65536 种选择，8 元素有 256 种，两者都能在一秒内穷举。源值相同时，顺序错误的输出与正确输出逐字节相等，所以测试无法发现索引表中两项交换之类的错误。`Ch05.AllSelections16` 因此让每个 lane 的值互不相同。

#### 练习 `sparse_filter`（延伸）

写一个稀疏版本 `filter_bytes_sparse_avx512`，签名与 `FilterFn` 相同：用 AVX-512 比较得到 64 位 mask，再用 `std::countr_zero` 与 `m &= m - 1` 逐个取出置位的位置，标量写出。临时把它加入 `filter_bytes_impls()`，现有的 `Ch05.*` 测试就会检查它。把它加入 `bench.cpp`，在 1 MiB 输入、选择率 0%、1%、10% 下与 `filter_bytes_avx512` 比较，找出两者的交叉点。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 广播阈值 | `_mm512_set1_epi8` | `vdupq_n_u8` |
| 无符号比较 | `_mm512_cmpge_epu8_mask`（结果为 mask） | `vcgeq_u8`（结果为向量） |
| 选择位图 | mask 本身 | `vandq_u8` 与权重、`vaddv_u8` |
| compress | `_mm512_maskz_compress_epi8` | `vtbl1_u8` + 查表 |
| 只写有效字节的 compress | `_mm512_mask_compressstoreu_epi8` | 局部数组 + `memcpy` |
| expand | `_mm512_maskz_expand_epi8`、`_mm512_maskz_expandloadu_epi8` | `vtbl1_u8` + 查表 |
| masked store | `_mm512_mask_storeu_epi8` | 无 |
| 计数 | `std::popcount`（`popcnt`） | `std::popcount` |
| 取半与读写 | `_mm512_loadu_si512` / `_mm512_storeu_si512` | `vget_low_u8`、`vget_high_u8`、`vld1_u8`、`vst1_u8` |

## 延伸阅读

- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html)：查 `_mm512_maskz_compress_epi8`、`_mm512_mask_compressstoreu_epi8` 与 `_mm512_maskz_expand_epi8` 的操作定义，注意内存形式的 compress 只写被选元素。
- [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：查 `vtbl1_u8` 对越界索引的定义与 `vaddv_u8` 的横向相加。
- [uops.info](https://uops.info/table.html)：按微架构查 `VPCOMPRESSB` 的寄存器形式与内存形式的 μop 数和吞吐量。
- [Highway quick reference](https://github.com/google/highway/blob/master/g3doc/quick_reference.md)：可移植 SIMD 库 Highway 的 `CompressStore` 允许覆盖有效 lane 之后的元素，对应本章契约。`CompressBlendedStore` 保证不改变之后的元素，但文档说明它可能实现为读回整个向量、混合后再写回，所以仍会访问这些地址。
