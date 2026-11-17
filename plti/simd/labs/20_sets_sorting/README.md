# 第 20 章 · 集合交集与排序网络

前面各章的算法基本只有一种合理的标量写法，SIMD 的任务是把它搬到向量上。本章的任务不同：同一个问题有几种复杂度不同的算法，哪一种更快取决于数据的规模比例和密度。我们先实现有序集合交集的三种写法，即标量合并、galloping 搜索和 4×4 块比较，测量它们在长度比 1:1 到 1:1024 下的耗时，再据此给出切换策略。随后讨论稠密集合的位图表示，它把交集变成按字 AND 加 popcount。最后实现 8 元素排序网络，把它放在 8 个向量上按列执行，一次排序 16 组（AVX-512）或 4 组（NEON）。

三部分共享一个结论：SIMD 加速的是一个算法内部的局部比较，它不能替代算法的选择。块比较在 1:1 时比标量合并快 4.9 倍，在 1:1024 时仍比 galloping 慢 24 倍。

先修：第 3 章（shuffle）、第 5 章（compress 与变长输出）、第 7 章（布局与 SoA）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、声明、`*_impls()` 列表、NEON 压缩表、8 元素排序网络 |
| `scalar.cpp` | 标量合并、galloping、位图计数与排序网络的参考实现 |
| `x86.cpp` | SSE + AVX-512VL 块比较、AVX-512 VPOPCNTDQ 位图计数、AVX-512F 列排序 |
| `neon.cpp` | NEON 块比较、位图计数与列排序 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 交集边界与长度比、保护页、位图计数、8! 穷举与 0-1 序列 |
| `bench.cpp` | 三种交集算法在四种长度比下的基准 |

```sh
cmake --build --preset release && ./build/release/labs/20_sets_sorting/ch20_test
./build/release/labs/20_sets_sorting/ch20_bench
```

## 20.1 契约与标量合并

本章的集合用严格递增的 `uint32_t` 数组表示。严格递增同时表达了"有序"和"无重复"，所以交集的结果也是一个集合，每个公共值只输出一次。多重集（允许重复）的交集要另外规定重复次数，本章不处理。

```cpp file=kernels.hpp
// 把 a 与 b 的交集按递增顺序写入 out[0..k)，返回 k。
// 要求 a、b 严格递增，out.size() >= min(a.size(), b.size())，out 与 a、b 不重叠。
// 实现可以把 out[k..out.size()) 当作暂存区写入任意内容，绝不写 out[out.size()..)。
using IntersectFn = std::size_t(Set a, Set b, std::span<std::uint32_t> out);
```

交集的大小不超过较小集合的大小，所以输出缓冲按 `min(|a|, |b|)` 准备就够了。暂存区条款与第 5 章相同：结果之后、容量之内的位置可以被写成任意值，容量之外的位置不能碰。20.4 节会说明，这里的容量上界比第 5 章的 `in.size()` 紧，完整宽度的 store 不能直接套用第 5 章的安全性证明。

标量参考是双指针合并。两个指针各指向一个数组，较小的一方前进，相等时输出并同时前进。

```cpp file=scalar.cpp
std::size_t merge_continue(Set a, Set b, std::size_t i, std::size_t j,
                           std::span<std::uint32_t> out, std::size_t k) {
  while (i < a.size() && j < b.size()) {
    if (a[i] < b[j]) {
      ++i;
    } else if (b[j] < a[i]) {
      ++j;
    } else {
      out[k++] = a[i];
      ++i;
      ++j;
    }
  }
  return k;
}
```

每次迭代至少推进一个指针，所以循环至多执行 `|a| + |b|` 次。例如 `a = {1, 4, 6, 9}`、`b = {4, 5, 9}` 时，指针依次比较 (1,4)、(4,4)、(6,5)、(6,9)、(9,9)，输出 4 与 9。输出值严格递增，因为每次输出后两个指针都越过了这个值。

`merge_continue` 从任意位置 `(i, j, k)` 继续合并，`intersect_merge` 从 `(0, 0, 0)` 调用它，块比较实现用它处理尾部。合并循环中的分支方向取决于数据。两个集合交织得越随机，分支预测器越难猜中。20.5 节测量了它在不同长度比下的耗时。

## 20.2 galloping：按小集合的长度付费

合并的代价是 `O(|a| + |b|)`。当 `a` 只有 64 个元素而 `b` 有 65536 个时，合并几乎把全部时间花在扫过 `b` 中与 `a` 无关的元素上。galloping（也叫指数搜索）让小集合的每个元素在大集合中跳跃查找，代价变为 `O(m log(n/m))`，其中 m 与 n 分别是小集合与大集合的长度。

```cpp file=scalar.cpp
// 返回 [lo, b.size()) 中第一个 b[p] >= x 的 p，不存在时返回 b.size()。
// 前提：lo == 0 或 b[lo - 1] < x。先以 1, 2, 4, ... 的步长向前探测，再在最后一段中二分。
std::size_t gallop(Set b, std::size_t lo, std::uint32_t x) {
  std::size_t hi = lo;
  std::size_t step = 1;
  while (hi < b.size() && b[hi] < x) {
    lo = hi + 1; // 不变量：b[lo - 1] < x
    hi += step;
    step *= 2;
  }
  // 答案在 [lo, hi] 中：hi < size 时 b[hi] >= x；否则答案在 [lo, size] 中。
  hi = std::min(hi, b.size());
  return static_cast<std::size_t>(std::lower_bound(b.begin() + static_cast<std::ptrdiff_t>(lo),
                                                   b.begin() + static_cast<std::ptrdiff_t>(hi),
                                                   x) -
                                  b.begin());
}
```

探测位置依次是 `lo`、`lo + 1`、`lo + 3`、`lo + 7`……，相邻探测的间距翻倍。探测到第一个 `b[hi] >= x` 时，答案落在上一次探测之后、`hi` 之前（含 `hi`），`std::lower_bound` 在这一段中二分。若答案距 `lo` 为 d 个位置，探测与二分各需约 log2 d 次比较。

例如 `b = {1, 4, 6, 9, 13, 20, 25, 31, 40}`、`x = 25`、`lo = 0`。下表每行是 `while` 循环的一次条件判断，后三列是执行循环体之后的值。最后一行条件不成立，三者保持不变。

| 探测 `hi` | `b[hi]` | `b[hi] < 25` | 之后的 `lo` | 之后的 `hi` | 之后的 `step` |
|---|---|---|---|---|---|
| 0 | 1 | 是 | 1 | 1 | 2 |
| 1 | 4 | 是 | 2 | 3 | 4 |
| 3 | 9 | 是 | 4 | 7 | 8 |
| 7 | 31 | 否，退出循环 | 4 | 7 | 8 |

退出时 `b[3] = 9 < 25 <= b[7] = 31`，答案在 `[4, 7]` 中。`std::lower_bound` 在 `[4, 7)` 中二分，读 `b[5] = 20` 与 `b[6] = 25`，得到 `p = 6`，找到。若 `[4, 7)` 中没有不小于 x 的元素，`lower_bound` 返回 7，这正是已知满足 `b[7] >= x` 的位置。整个查找读了 `b` 的 6 个元素，合并要逐个读过前 7 个。

```cpp file=scalar.cpp
std::size_t intersect_galloping(Set a, Set b, std::span<std::uint32_t> out) {
  if (a.size() > b.size()) {
    std::swap(a, b); // 让 a 是较小的集合
  }
  std::size_t k = 0;
  std::size_t lo = 0; // a 递增，下一个元素的位置不会在 lo 之前
  for (const std::uint32_t x : a) {
    lo = gallop(b, lo, x);
    if (lo == b.size()) {
      break;
    }
    if (b[lo] == x) {
      out[k++] = x;
      ++lo;
    }
  }
  return k;
}
```

外层循环遍历小集合，每次从上一次的位置继续 galloping。`a` 严格递增，所以下一个元素在 `b` 中的位置不会早于 `lo`，前提 `b[lo - 1] < x` 一直成立。小集合的 m 个元素把大集合分成 m 段，每段平均长 n/m，总代价约 `2m log2(n/m)` 次比较。

m = 64、n = 65536 时，n/m = 1024，galloping 约需 64 × 2 × 10 ≈ 1300 次比较，合并要做约 65600 次迭代。长度比接近 1:1 时情况反过来：每个元素的 d 很小，galloping 的每一步都包含一个难以预测的分支，常数比合并大。20.5 节的测量给出两者在本机上的交叉点。

## 20.3 块比较：一次比较 16 对

块比较把合并的粒度从一个元素放大到 4 个元素。每一步取 `a` 的 4 个元素与 `b` 的 4 个元素，比较全部 4 × 4 = 16 对，得到 `a` 块中哪些元素出现在 `b` 块中，再把这些元素压缩写出。这类做法见于 Schlegel 等人与 Lemire 等人的工作，本节采用 4×4 全对比较的形式。

16 对比较由 4 次逐 lane 比较完成。第 r 次比较前，把 `b` 块轮转 r 个 lane，使 `a` 的 lane l 对上 `b` 的 lane `(l + r) mod 4`。r 取 0、1、2、3 时，`a` 的每个 lane 恰好遇到 `b` 的每个 lane 一次。

取 `a = {2, 5, 9, 11}`、`b = {3, 5, 11, 12}`。下表每行是一次轮转后的 `b` 与逐 lane 比较的结果。

| r | 轮转后的 b | a[0]=2 | a[1]=5 | a[2]=9 | a[3]=11 |
|---|---|---|---|---|---|
| 0 | 3 5 11 12 | 2≠3 | **5=5** | 9≠11 | 11≠12 |
| 1 | 5 11 12 3 | 2≠5 | 5≠11 | 9≠12 | 11≠3 |
| 2 | 11 12 3 5 | 2≠11 | 5≠12 | 9≠3 | 11≠5 |
| 3 | 12 3 5 11 | 2≠12 | 5≠3 | 9≠5 | **11=11** |

四行按 lane 取 OR 后，lane 1 与 lane 3 为真，mask 为 `0b1010`。压缩写出 5 与 11。`a` 块最大值 11 小于 `b` 块最大值 12，所以推进 `a`。`b` 块中的 12 仍可能出现在 `a` 的下一块中，`b` 块保留。

推进规则是合并规则在块上的推广。若 `a` 块最大值小于 `b` 块最大值，`a` 块中的每个元素都小于 `b` 块的最大值，也就小于 `b` 之后各块的全部元素，它们不会再匹配，`a` 块可以丢弃。反之推进 `b`，两个最大值相等时两块都已处理完毕，同时推进。一个公共值 v 在 `a` 中只属于一个块，在 `b` 中也只属于一个块，这对块至多被比较一次，所以 v 至多输出一次。每一步的输出都大于之前所有步的输出，结果保持递增。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512vl"))) std::size_t
intersect_block_avx512vl(Set a, Set b, std::span<std::uint32_t> out) {
  std::size_t i = 0;
  std::size_t j = 0;
  std::size_t k = 0;
  while (a.size() - i >= 4 && b.size() - j >= 4) {
    const __m128i va = _mm_loadu_si128(reinterpret_cast<const __m128i *>(a.data() + i));
    const __m128i vb = _mm_loadu_si128(reinterpret_cast<const __m128i *>(b.data() + j));
    // vb 轮转 0..3 个 lane：第 r 次比较让 a[l] 对上 b[(l + r) % 4]，四次覆盖全部 16 对。
    const __m128i rot1 = _mm_shuffle_epi32(vb, _MM_SHUFFLE(0, 3, 2, 1));
    const __m128i rot2 = _mm_shuffle_epi32(vb, _MM_SHUFFLE(1, 0, 3, 2));
    const __m128i rot3 = _mm_shuffle_epi32(vb, _MM_SHUFFLE(2, 1, 0, 3));
    const __m128i eq = _mm_or_si128(
        _mm_or_si128(_mm_cmpeq_epi32(va, vb), _mm_cmpeq_epi32(va, rot1)),
        _mm_or_si128(_mm_cmpeq_epi32(va, rot2), _mm_cmpeq_epi32(va, rot3)));
    // 每个 lane 的最高位组成 4 位 mask：bit l 为 1 表示 a[i + l] 出现在 b 的当前块中。
    const auto m = static_cast<unsigned>(_mm_movemask_ps(_mm_castsi128_ps(eq)));
    // 只写 popcount(m) 个元素，写入 [k, k + popcount(m))，不碰其后的位置。
    _mm_mask_compressstoreu_epi32(out.data() + k, static_cast<__mmask8>(m), va);
    k += static_cast<std::size_t>(std::popcount(m));
    // 最大值较小的一方已经处理完毕；相等时两方同时推进。
    const std::uint32_t amax = a[i + 3];
    const std::uint32_t bmax = b[j + 3];
    i += amax <= bmax ? 4 : 0;
    j += bmax <= amax ? 4 : 0;
  }
  return merge_continue(a, b, i, j, out, k);
}
```

`_mm_shuffle_epi32` 的立即数 `_MM_SHUFFLE(d, c, b, a)` 表示结果的 lane 0..3 依次取源的 lane a、b、c、d。`_MM_SHUFFLE(0, 3, 2, 1)` 因此得到 `b[1] b[2] b[3] b[0]`，即轮转 1 个 lane。四次 `_mm_cmpeq_epi32` 的结果按 lane 取 OR，相等的 lane 为全 1。`_mm_movemask_ps` 把 4 个 lane 的最高位收集成 4 位整数，它属于 SSE，只是借用浮点视图读取符号位。

写出用 AVX-512VL 的 `_mm_mask_compressstoreu_epi32`，它把 mask 选中的 lane 按升序连续写到内存，只写 popcount 个元素。以上面的例子为例，`va = {2, 5, 9, 11}`、`m = 0b1010`，它写 `out[k] = 5`、`out[k + 1] = 11`，不碰 `out[k + 2..)`，随后 `k` 增加 `popcount(0b1010) = 2`。下一步的结果从新的 `k` 开始接着写，输出因此连续无空位。在这个函数中，它是唯一需要 AVX-512 的指令，前面的比较都是 SSE2。`intersect_impls()` 用 `cpu::avx512vl()` 检查后才加入它。没有 AVX-512 的机器可以改用 20.4 节的 16 行查找表加 `pshufb`，表的格式已经兼容 `pshufb`。

循环条件保证两个 load 都在数组内。两块中任一方不足 4 个元素时，`merge_continue` 从当前的 `(i, j, k)` 接着做标量合并。尾部不会重复输出：一个已经输出的公共值所在的两块中，至少有一块已被越过，所以它不同时出现在 `a[i..)` 与 `b[j..)` 中。

GCC 14 把推进的两行编译成一个条件分支。长度比悬殊时，分支几乎总是推进大集合一方，预测器能猜中。长度比 1:1 时方向接近随机。

我们也测了强制无分支的写法（各组重复 5 次）：它在 1:4 与 1:8 下快 4% 到 14%，在 1:1 与 1:2 下慢约 10%，在 1:64 及更悬殊的长度比下慢 9% 到 13%。无分支时下一步的 load 地址要等这一步的比较结果，循环携带依赖变长。有分支时处理器按预测提前发出下一步的 load。我们保留分支写法，因为它在两端都更快。

## 20.4 NEON：查表压缩与输出容量

NEON 的比较部分与 x86 一一对应：`vextq_u32(vb, vb, r)` 把 `vb` 与自身拼接后从 lane r 开始取 4 个 lane，结果正是轮转 r 个 lane。NEON 没有 compress 指令，我们沿用第 5 章的查表方法。4 个 lane 的 mask 只有 16 种，表只需 16 行，每行 16 个字节索引。

```cpp file=kernels.hpp
// NEON 软件 compress 的查找表，16 行 x 16 字节。第 m 行把 m 中置位的 32 位 lane
// 按升序排到前面：lane l 占字节 4l..4l+3。其余字节为 0xFF，vqtbl1q_u8 对 >= 16 的
// 索引输出 0，x86 的 pshufb 对最高位为 1 的索引也输出 0，同一张表两边都能用。
```

20.3 节例子的 mask 是 `0b1010`，对应行是 `{4, 5, 6, 7, 12, 13, 14, 15, 0xFF × 8}`。`vqtbl1q_u8` 按这一行从 `a` 块取字节，结果的前两个 lane 是 5 与 11，后两个 lane 是 0。`test.cpp` 用 `static_assert` 检查这一行，并在任何平台上用标量模拟 `vqtbl1q_u8` 验证全部 16 行。

```cpp file=neon.cpp
    const unsigned m = vaddvq_u32(vandq_u32(eq, weights));
    const uint8x16_t packed =
        vqtbl1q_u8(vreinterpretq_u8_u32(va), vld1q_u8(compress4_table[m].data()));
    const auto cnt = static_cast<std::size_t>(std::popcount(m));
    if (out.size() - k >= 4) {
      vst1q_u8(reinterpret_cast<std::uint8_t *>(out.data() + k), packed); // 写入 [k, k + 4)
    } else {
      // 剩余容量不足 4 个元素时，完整 store 会越过 out 的末尾，改为只复制有效的 cnt 个。
      std::uint32_t tmp[4];
      vst1q_u8(reinterpret_cast<std::uint8_t *>(tmp), packed);
      std::memcpy(out.data() + k, tmp, cnt * sizeof(std::uint32_t));
    }
```

mask 的计算与第 5 章相同：比较结果与权重 `{1, 2, 4, 8}` 相与后横向相加。例子中相与得到 `{0, 2, 0, 8}`，和为 10，即 `0b1010`。查表压缩之后的写出分两条路径，原因是块比较的输出容量比第 5 章紧。

第 5 章证明完整宽度的 store 安全时用了两条事实。(i) 已输出的元素数不超过已消费的输入数（第 5 章记作 `j <= i`，那里 j 是输出位置，与本章 `b` 的下标 j 无关）。(ii) 容量等于输入长度。两条合起来，写入范围 `[j, j + W)` 落在 `[0, i + W)` 内，而当前块完整位于输入内，所以 `i + W` 不超过容量。块比较中两条都不成立。容量是 `min(|a|, |b|)`，可能小于 `|a|`。同一个 `a` 块可能与几个 `b` 块比较，它的元素分几次输出，输出位置 `k` 可以超过 `a` 的读位置 `i`。取 `a = {1, 2, 3, 10}`、`b = {1, 2, 3, 4, 10, 11, 12, 13}`，容量 `min(4, 8) = 4`。

| 步 | a 块 | b 块 | mask | k（之前） | 完整 store 写入 | 推进 |
|---|---|---|---|---|---|---|
| 1 | 1 2 3 10 | 1 2 3 4 | `0b0111` | 0 | `out[0..4)` | b |
| 2 | 1 2 3 10 | 10 11 12 13 | `0b1000` | 3 | `out[3..7)` | a |

第 2 步时 `a` 块尚未推进，`i = 0` 而 `k = 3`。完整 store 越过 `out` 末尾 3 个元素，而这次调用的结果 `{1, 2, 3, 10}` 恰好填满容量。所以 NEON 版本在剩余容量至少 4 个元素时用完整 store，否则先存到局部数组再复制 cnt 个元素。这个分支在长输入中几乎总走第一条路径，预测器能猜中。

`Ch20.IntersectEdgeCases` 用上表的输入检查容量之后的哨兵，`Ch20.IntersectGuardPage` 把 `out` 放在保护页前，容量恰好为 `min(|a|, |b|)`。x86 版本的 compress store 只写有效元素，不需要这个分支。

## 20.5 测量与切换策略

`bench.cpp` 固定大集合为 65536 个元素，小集合取 65536 / ratio 个元素，ratio 取 1、16、64、1024。两个集合独立地从 `[0, 2^18)` 中均匀抽取，大集合的密度为 1/4，所以小集合约有 1/4 的元素落在交集中。三种实现共 12 组。

下表在本机 Intel Xeon Gold 5418Y（Sapphire Rapids）上测得，GCC 14.2 Release 构建，Google Benchmark 每组重复 10 次取中位数，进程绑定在一个核上。测量时机器上有其他负载，两轮测量的中位数相差不超过 5%，表中是第一轮的数字。单位为 µs。

| 长度比 | 小集合 | merge | galloping | block_avx512vl |
|---|---|---|---|---|
| 1:1 | 65536 | 650 | 811 | 133 |
| 1:16 | 4096 | 65.8 | 107 | 39.2 |
| 1:64 | 1024 | 54.4 | 12.3 | 33.1 |
| 1:1024 | 64 | 46.9 | 1.22 | 29.4 |

从表中可以读出三点。(i) 1:1 时块比较比合并快 4.9 倍，galloping 最慢。(ii) 合并与块比较的耗时随长度比下降得很慢，1:1024 时仍要扫过整个大集合，块比较在这里比 galloping 慢 24 倍。(iii) galloping 的耗时主要由小集合的长度决定，从 1:16 到 1:1024，每个小集合元素耗时 12 到 26 ns，1:64 时它已经最快。

块比较每一步的耗时在 1:1 时约为 1:1024 时的 2.3 倍，分支误预测是原因之一。1:1 时共 31704 步，每步约 4.2 ns。1:1024 时共 16122 步，每步约 1.8 ns。步数由一个按同样规则推进的计数程序得出。推进方向在 1:1 时改变 24909 次，在 1:1024 时只改变 32 次。`perf stat` 显示，1:1 时每次调用约有 1 万次分支误预测，1:1024 时约 140 次。20.3 节的无分支写法在 1:1 下并不更快，所以误预测解释不了全部差距，其余原因我们没有确定。

galloping 与块比较的交叉点在 1:48 附近，下面的 `gallop_ratio` 取这个值。为确定它，我们另外把长度比在 32 到 64 之间以 8 为步长测了一轮（每组重复 5 次）。galloping 在 1:32、1:48、1:64 下分别是 56.3、34.5、15.1 µs，块比较分别是 35.2、33.8、33.0 µs。galloping 在 1:64 下的耗时在不同轮次之间波动较大（这一轮 15.1 µs，上表 12.3 µs），两者都远低于块比较，不影响交叉点的位置。

```cpp file=kernels.hpp
inline constexpr std::size_t gallop_ratio = 48;
inline std::size_t intersect_adaptive(Set a, Set b, std::span<std::uint32_t> out) {
  static IntersectFn *const block = intersect_block_best();
  const std::size_t small = std::min(a.size(), b.size());
  const std::size_t large = std::max(a.size(), b.size());
  if (large > small * gallop_ratio) {
    return intersect_galloping(a, b, out);
  }
  return block(a, b, out);
}
```

`intersect_adaptive` 在长度比超过 48 时用 galloping，否则用本机的块比较实现。`intersect_block_best()` 在没有原生实现时返回 `intersect_merge`。这时阈值应当改小：本机上合并与 galloping 在 1:16 时分别是 65.8 与 107 µs，在 1:32 时分别是 58.5 与 56.3 µs，交叉点略低于 1:32。

阈值还依赖数据分布。小集合的元素若集中在大集合的一小段内，galloping 的每次跳跃更短，块比较却仍要扫过两个集合重叠的范围。练习 `intersect_switch` 要求在你的机器上重新测定这个阈值。

## 20.6 稀疏数组与稠密位图

有序数组适合稀疏集合。集合稠密时，位图（bitmap）更紧凑，交集也更简单。值域大小为 U 的位图占 U/8 字节，第 x 位为 1 表示 x 在集合中。两个位图的交集是按字 AND，交集大小是 AND 结果的 popcount。

以 16 位的局部值域为例，U = 65536，完整位图占 8192 字节。k 个元素的 `uint16_t` 数组约占 2k 字节。k = 4096 时两者的载荷大小相等，k 更小时数组更省空间。Roaring 位图就以 4096 为界，在每个 16 位的块中选择数组或位图容器，还为连续段提供 run 容器。切换阈值还受操作成本与元数据影响，例如数组与位图求交需要逐个测试位。本节只实现两个位图的交集计数。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512vpopcntdq"))) std::uint64_t
bitset_and_count_avx512(std::span<const std::uint64_t> a, std::span<const std::uint64_t> b) {
  const std::size_t n = a.size();
  __m512i acc = _mm512_setzero_si512(); // 8 个 uint64 lane，每块每 lane 至多加 64
  std::size_t i = 0;
  for (; n - i >= 8; i += 8) {
    const __m512i x = _mm512_loadu_si512(a.data() + i);
    const __m512i y = _mm512_loadu_si512(b.data() + i);
    acc = _mm512_add_epi64(acc, _mm512_popcnt_epi64(_mm512_and_si512(x, y)));
  }
  return static_cast<std::uint64_t>(_mm512_reduce_add_epi64(acc)) +
         bitset_and_count_scalar(a.subspan(i), b.subspan(i));
}
```

每块读两个位图各 8 个字，`_mm512_and_si512` 求交，`_mm512_popcnt_epi64` 对每个 64 位 lane 求 popcount，结果加到 64 位累加器上，不会溢出。例如某个 lane 中 `x = 0b1011`、`y = 0b0110`，AND 得 `0b0010`，popcount 为 1。`_mm512_popcnt_epi64` 属于 AVX512_VPOPCNTDQ 扩展。`bitset_and_count_impls()` 用 `cpu::avx512vpopcntdq()` 检测它。8192 字节的位图恰好是 128 个 64 字节块。

NEON 的 `vcntq_u8` 只给出每个字节的置位数，至多为 8。按第 1 章的思路，我们先在 8 位累加器中累加若干块，再逐级拓宽。

```cpp file=neon.cpp
  while (n - i >= 2) {
    // vcntq_u8 给出每个字节的置位数，至多 8。31 * 8 = 248 <= 255，
    // 所以 uint8 累加器连续累加 31 块后必须拓宽并倒进 uint64 累加器。
    uint8x16_t acc = vdupq_n_u8(0);
    for (int block = 0; block < 31 && n - i >= 2; ++block, i += 2) {
      const uint8x16_t x = vreinterpretq_u8_u64(vld1q_u64(a.data() + i));
      const uint8x16_t y = vreinterpretq_u8_u64(vld1q_u64(b.data() + i));
      acc = vaddq_u8(acc, vcntq_u8(vandq_u8(x, y)));
    }
    total = vpadalq_u32(total, vpaddlq_u16(vpaddlq_u8(acc)));
  }
```

内层循环每块处理 2 个字，至多 31 块。上界 31 × 8 = 248 不超过 255。倒出时 `vpaddlq_u8` 把 16 个字节成对相加为 8 个 16 位 lane，`vpaddlq_u16` 再成对相加为 4 个 32 位 lane，`vpadalq_u32` 成对相加并累加进 2 个 64 位 lane。以全 1 输入为例，内层循环跑满 31 块后 `acc` 的 16 个字节都是 248。`vpaddlq_u8` 得到 8 个 496，`vpaddlq_u16` 得到 4 个 992，`vpadalq_u32` 给 `total` 的 2 个 lane 各加 1984，合计 3968，等于 31 块 × 2 个字 × 64 位。若省掉 31 块的上限，第 32 块会让每个字节累加到 256 而回绕为 0。`Ch20.BitsetAndCount` 用全 1 的位图检查这条路径。

## 20.7 排序网络与 compare-exchange

排序网络是一串固定的 compare-exchange。每个 compare-exchange 作用于一对位置 (lo, hi)，把较小值放到 lo、较大值放到 hi。比较哪些位置与数据无关，所以网络没有依赖数据的分支，适合 SIMD：一次 compare-exchange 就是一条 min 加一条 max。

我们用 Batcher 奇偶归并排序在 8 个输入上的网络。它有 19 个 compare-exchange，分 6 层，同一层内的比较对互不相交。19 是 8 输入排序网络比较次数的已知最小值。

```cpp file=kernels.hpp
inline constexpr std::array<CompareExchange, 19> sort8_network = {{
    {0, 1}, {2, 3}, {4, 5}, {6, 7}, // 第 1 层
    {0, 2}, {1, 3}, {4, 6}, {5, 7}, // 第 2 层
    {1, 2}, {5, 6},                 // 第 3 层
    {0, 4}, {1, 5}, {2, 6}, {3, 7}, // 第 4 层
    {2, 4}, {3, 5},                 // 第 5 层
    {1, 2}, {3, 4}, {5, 6},         // 第 6 层
}};
```

前三层把位置 0..3 与 4..7 各自排好：第 1 层排好相邻的对，第 2、3 层把两对归并成 4 个有序元素。后三层把两段长 4 的有序序列归并。例如输入 `{5, 1, 7, 3, 0, 6, 2, 4}`，第 1 层后是 `{1, 5, 3, 7, 0, 6, 2, 4}`，第 2 层后是 `{1, 5, 3, 7, 0, 4, 2, 6}`，第 3 层后是 `{1, 3, 5, 7, 0, 2, 4, 6}`，两半各自有序。第 4 层比较 (0,4)、(1,5)、(2,6)、(3,7) 后得到 `{0, 2, 4, 6, 1, 3, 5, 7}`，第 5 层得到 `{0, 2, 1, 3, 4, 6, 5, 7}`，第 6 层得到 `{0, 1, 2, 3, 4, 5, 6, 7}`。

```cpp file=scalar.cpp
void sort8_scalar(std::array<std::uint32_t, 8> &v) {
  for (const auto [lo, hi] : sort8_network) {
    const std::uint32_t x = std::min(v[lo], v[hi]);
    const std::uint32_t y = std::max(v[lo], v[hi]);
    v[lo] = x;
    v[hi] = y;
  }
}
```

网络的正确性靠穷举验证。8 个互不相同的值有 8! = 40320 种排列，`Ch20.Sort8AllPermutations` 逐个检查。重复值另外检查。0-1 原理指出，一个比较网络若能排好全部 0/1 序列，就能排好任意输入，8 个位置的 0/1 序列只有 256 种。`Ch20.Sort8ZeroOneAndDuplicates` 检查这 256 种，并加入含重复值和最高位为 1 的随机输入。

## 20.8 列排序与寄存器内排序

网络可以用两种方式映射到向量上。列排序把 8 个向量看作矩阵的 8 行，每个 lane 是一列，对每一列独立地执行网络。compare-exchange (lo, hi) 变成第 lo 行与第 hi 行之间的逐 lane min 与 max，不需要任何 shuffle。

```cpp file=x86.cpp
  for (; width - c >= 16; c += 16) {
    // 第 r 个向量是第 r 行的 16 个元素：每个 lane 是一列，16 列同时排序。
    __m512i v[8];
    for (std::size_t r = 0; r < 8; ++r) {
      v[r] = _mm512_loadu_si512(p + r * width + c);
    }
#pragma GCC unroll 19
    for (const auto [lo, hi] : sort8_network) {
      const __m512i x = _mm512_min_epu32(v[lo], v[hi]);
      v[hi] = _mm512_max_epu32(v[lo], v[hi]);
      v[lo] = x;
    }
    for (std::size_t r = 0; r < 8; ++r) {
      _mm512_storeu_si512(p + r * width + c, v[r]);
    }
  }
```

矩阵按行存储，第 r 行从 `p + r * width` 开始，契约见 `kernels.hpp` 中的 `Sort8ColumnsFn`。每次迭代从 8 行各读 16 个元素，按网络做 19 次 min/max，再写回，16 列同时排好。`_mm512_min_epu32` 是无符号比较，`0x80000000` 大于 1。误用有符号的 `_mm512_min_epi32` 会把它当作负数，`Ch20.Sort8ColumnsWidths` 的随机值包含这类数。

网络是编译期常量，`#pragma GCC unroll 19` 让循环完全展开。GCC 14 把网络部分编译为 19 条 `vpminud` 与 19 条 `vpmaxud`，函数中没有栈访问，8 个向量始终在寄存器中。宽度不是 16 的倍数时，剩余的列由 `sort8_columns_from` 逐列标量排序。

NEON 版本结构相同，用 `vminq_u32` 与 `vmaxq_u32`，每次排序 4 列。

```cpp file=neon.cpp
#pragma GCC unroll 19
    for (const auto [lo, hi] : sort8_network) {
      const uint32x4_t x = vminq_u32(v[lo], v[hi]);
      v[hi] = vmaxq_u32(v[lo], v[hi]);
      v[lo] = x;
    }
```

寄存器内排序是另一种映射：要排序的 8 个元素放在同一个寄存器的 8 个 lane 中。这时每层的比较对位于不同 lane，要先用 shuffle 把每对中的一个元素移到另一个元素所在的 lane，做 min 与 max，再用 blend 按层的方向把结果拼回。以第 1 层为例，要把 `{v0, v1, ..., v7}` 重排为 `{v1, v0, v3, v2, ...}`，min/max 后在偶数 lane 取 min、奇数 lane 取 max。每层多出一次 shuffle 和一次 blend。bitonic 网络的比较模式规则，适合这种做法。

两种映射回答不同的问题。列排序要求数据已经是 SoA 布局（第 7 章），它适合同时排序许多独立的小组，例如一批 8 个候选的 top-k。寄存器内排序处理一组连续存放的元素，它是向量化排序器的基本情形。

记录排序需要额外的约束：交换决策必须同步作用于 payload。每个 compare-exchange 先比较 key 得到一个 mask，再用同一个 mask 在 key 与 payload 两列中做选择。独立地对两列排序只会得到两个各自有序的列，记录之间的对应关系被打乱。练习 `sort8_kv` 实现这一点。

小块网络只是排序器的构件。一个完整的向量化排序器还要把小块归并成长序列或按枢轴分区，管理临时内存，并处理不足一块的尾部。所以 16 组 8 元素排序的吞吐量不能直接换算成全数组排序的吞吐量。整数比较的语义也比浮点简单：浮点排序还要规定 NaN 的位置、正负零的次序，以及是否要求稳定。

## 测试

`test.cpp` 把每个交集实现与 `intersect_merge` 对照，参数按 `(a, b)` 与 `(b, a)` 两种顺序各调用一次。输出缓冲容量恰好为 `min(|a|, |b|)`，其后跟 8 个哨兵，检查容量之外未被写。

- `Ch20.GallopingExample` 是 20.2 节的查找例子，`Ch20.BlockExample` 是 20.3 节的 4+4 例子，`Ch20.Sort8LayerExample` 逐层检查 20.7 节的排序例子。`Ch20.Compress4TableModel` 用标量模拟 `vqtbl1q_u8` 验证 16 行压缩表。
- `Ch20.IntersectEdgeCases` 覆盖空集、全相等（长度 1 到 1000，每次块比较 mask 全 1 且两方同时推进）、奇偶交错（值域交织但交集为空）、全集与偶数集、值域不相交、最高位为 1 的值，以及 20.4 节的容量反例。
- `Ch20.IntersectSmallRandom` 让两个集合的长度各取 0 到 33 中的 14 个值，值域很小，交集稠密，块边界与标量尾部的各种组合都会出现。
- `Ch20.IntersectRatios` 用 32768 个元素的大集合，在 1:1、1:16、1:1024 下各测两种小集合：一半取自大集合，或完全独立。
- `Ch20.IntersectGuardPage` 把 `a`、`b`、`out` 都贴在保护页前，越过任一数组末尾的读写都会触发段错误。
- `Ch20.BitsetAndCount` 取长度 0 到 4099 个字，包括不足一块和全 1 输入。
- `Ch20.NetworkShape`、`Ch20.Sort8AllPermutations`、`Ch20.Sort8ZeroOneAndDuplicates` 检查网络本身。`Ch20.Sort8ColumnsAllPermutations` 把 40320 个排列和 5 个 0/1 序列放进 40325 列，一次调用排好，宽度不是 16 的倍数，尾部列也被覆盖。`Ch20.Sort8ColumnsWidths` 用随机矩阵检查各种宽度下与标量逐列一致。

```sh
./build/release/labs/20_sets_sorting/ch20_test --gtest_filter='Ch20.*'
```

NEON 实现已在 qemu 下验证正确性。qemu 的运行时间不反映任何真实 CPU 的性能。

## 练习

#### 练习 `sort8_kv`（推荐）

在 `exercises.cpp` 中实现 `sort8_kv_scalar` 与本机对应的原生版本。`keys` 与 `values` 是两个同形的 8 × width 矩阵，按 key 对每一列排序，value 跟随 key 移动。对网络中的每一对 (lo, hi)，在 `key[hi] < key[lo]` 时交换两行的 key 与 value。下面的伪代码写出一次 compare-exchange，每个变量是一行的一个向量，`?:` 逐 lane 选择。

```
swap  = k[hi] < k[lo]          // 每个 lane 一位：这一列是否交换
k[lo], k[hi] = swap ? k[hi] : k[lo],  swap ? k[lo] : k[hi]
v[lo], v[hi] = swap ? v[hi] : v[lo],  swap ? v[lo] : v[hi]   // 用同一个 swap
```

例如某一列中 `k[lo] = 7, v[lo] = 100`，`k[hi] = 3, v[hi] = 200`。`swap` 为真，交换后 `k[lo] = 3, v[lo] = 200`，`k[hi] = 7, v[hi] = 100`，每个 value 仍与原来的 key 在同一行。两个 key 相等时 `swap` 为假，不交换。

AVX-512 用 `_mm512_cmplt_epu32_mask(k[hi], k[lo])` 得到交换 mask。`_mm512_mask_blend_epi32(m, x, y)` 在 mask 位为 1 的 lane 取 y、为 0 的 lane 取 x，所以新的 `k[lo]` 是 `_mm512_mask_blend_epi32(swap, k[lo], k[hi])`，其余三个同理。NEON 用 `vcltq_u32` 得到全 1 / 全 0 的比较向量，`vbslq_u32(mask, x, y)` 在 mask 位为 1 处取 x，所以新的 `k[lo]` 是 `vbslq_u32(swap, k[hi], k[lo])`。尾部的列用标量处理。

测试 `Ch20Exercise.Sort8Kv` 中的 key 有大量重复，所以它只要求每列 key 有序，且每列的 (key, value) 多重集不变。每个 value 唯一，若 value 没有跟随 key 移动，多重集会改变。

#### 练习 `intersect_switch`（实践）

把 `bench.cpp` 中的长度比改为 `->RangeMultiplier(2)->Range(1, 1024)`，在你的机器上测量块比较与 galloping 的耗时，找出交叉点，与 `gallop_ratio = 48` 比较。再把小集合改为集中在大集合值域的前 1/16 中，重新测量，说明交叉点为什么移动。最后去掉原生块比较（`-DSIMD_ENABLE_NATIVE=OFF`），测量合并与 galloping 的交叉点。

#### 练习 `ratio`（思考）

为什么一个交集算法在 1:1 的长度比下很快，却可能在 1:1024 下很慢。

答案：线性扫描的代价与两个集合的总长度成正比。1:1024 时它要读完大集合，其中几乎所有元素都与小集合无关。galloping 根据小集合的每个元素跳过大集合中的长区间，代价约为 `2m log2(n/m)`。SIMD 只把线性扫描的常数缩小几倍，弥补不了访问次数上数量级的差距。本机上块比较在 1:1024 时比 galloping 慢 24 倍。

#### 练习 `kv_columns`（思考）

排序 key-value 对时，为什么不能独立地对 key 列和 value 列排序。

答案：key 与 value 是同一条记录的两个字段，每次交换都必须同时作用于两者。独立排序得到的 value 列只是 value 的有序排列，与 key 的对应关系丢失了。只有当应用本来不需要这种对应关系时，独立排序才可以接受。

## 本章 intrinsic

| 操作 | AVX-512 / SSE | NEON |
|---|---|---|
| 128 位读入 | `_mm_loadu_si128` | `vld1q_u32` |
| 轮转 lane | `_mm_shuffle_epi32` | `vextq_u32` |
| 32 位相等比较 | `_mm_cmpeq_epi32`（结果为向量） | `vceqq_u32` |
| 合并比较结果 | `_mm_or_si128` | `vorrq_u32` |
| 4 位 mask | `_mm_movemask_ps` | `vandq_u32` 与权重、`vaddvq_u32` |
| 压缩写出 | `_mm_mask_compressstoreu_epi32`（AVX-512VL） | `vqtbl1q_u8` + 查表、`vst1q_u8` |
| 位图交集 | `_mm512_and_si512` | `vandq_u8` |
| popcount | `_mm512_popcnt_epi64`（VPOPCNTDQ） | `vcntq_u8` |
| 拓宽归约 | `_mm512_add_epi64`、`_mm512_reduce_add_epi64` | `vpaddlq_u8`、`vpaddlq_u16`、`vpadalq_u32`、`vaddvq_u64` |
| 无符号 min / max | `_mm512_min_epu32` / `_mm512_max_epu32` | `vminq_u32` / `vmaxq_u32` |
| 练习：比较与选择 | `_mm512_cmplt_epu32_mask`、`_mm512_mask_blend_epi32` | `vcltq_u32`、`vbslq_u32` |

## 延伸阅读

- Benjamin Schlegel, Thomas Willhalm, Wolfgang Lehner，Fast Sorted-Set Intersection using SIMD Instructions（ADMS 2011）：用 SSE4.2 的字符串比较指令做块比较的早期工作。
- Daniel Lemire, Leonid Boytsov, Nathan Kurz，[SIMD Compression and the Intersection of Sorted Integers](https://arxiv.org/abs/1401.6399)（Software: Practice and Experience, 2016）：比较了标量合并、galloping 与多种 SIMD 交集算法在不同长度比下的表现。
- [CRoaring](https://github.com/RoaringBitmap/CRoaring)：Roaring 位图的 C 实现。读 `src/containers/` 中数组、位图与 run 三种容器之间的交集函数，看它如何按容器类型选择算法。
- Donald E. Knuth，*The Art of Computer Programming, Vol. 3*，5.3.4 节：排序网络、Batcher 归并与 0-1 原理。
- [x86-simd-sort](https://github.com/intel/x86-simd-sort) 与 Highway 的 [vqsort](https://github.com/google/highway/tree/master/hwy/contrib/sort)：生产级向量化排序器，小块排序网络只是其中分区与归并之外的一部分。
- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html) 与 [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：查本章各 intrinsic 的定义与所需扩展。
