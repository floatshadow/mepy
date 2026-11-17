# 第 21 章 · 进阶方向：寻找新的并行维度

前面多数章节的任务自带一个并行维度：一块中的 64 个或 16 个字节彼此独立，或者只通过一个可以 scan 的状态相连。本章的任务没有现成的维度。histogram 的各个字节写同一张表，相同的字节写同一个计数器。LZ 匹配要在许多候选中搜索。编辑距离的每个单元依赖三个邻居。面对这类任务，第一步是画出依赖图和数据表示，找出哪些工作彼此独立：块内的 lane、私有的子表、一批互不相关的任务，或者一个机器字中的各个位。

本章介绍七个方向。21.1 histogram 与 21.2 最长公共前缀做成完整的可运行实验。21.3 至 21.7 写成设计说明，每份都按同样六项展开：问题、依赖图、并行维度、正确性契约、反例输入、测量计划。练习 `design_note` 要求读者选其中一个方向，按这六项写出自己的设计说明并做一个原型。

先修：第 1、2 章，以及第 3、6、7、8、17 章中与所选方向相关的部分。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、声明、`*_impls()` 列表、`LzStats` 与 LZ 参数 |
| `scalar.cpp` | histogram 与公共前缀的标量参考，贪心 LZ 解析 `lz_greedy` |
| `x86.cpp` | AVX-512CD histogram，AVX-512BW 公共前缀 |
| `neon.cpp` | NEON 公共前缀 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 分布、长度、块边界与保护页测试 |
| `bench.cpp` | histogram 在四种分布下的耗时，LZ 解析与公共前缀核心的对照 |

```sh
cmake --build --preset release && ./build/release/labs/21_advanced_topics/ch21_test
./build/release/labs/21_advanced_topics/ch21_bench
```

## 21.1 Histogram：重复索引是写冲突

histogram 统计每个字节值出现的次数。契约要求重复值逐个计入，这一条决定了本节的全部难点。

```cpp file=kernels.hpp
// 返回 in 中每个字节值的出现次数。重复值必须逐个计入。
using Histogram = std::array<std::uint64_t, 256>;
```

例如输入 `{7, 7, 7, 255}` 的结果是 `counts[7] = 3`、`counts[255] = 1`，其余为 0。

直接的向量化是：读 16 个下标，gather 16 个旧计数，各加 1，再 scatter 回去。这个做法在同一块内有重复下标时出错。对 `{7, 7, 7, 255}`，三个 lane 都 gather 到 `counts[7] = 0`，各自加 1 后把 1 写回同一个地址三次，结果是 `counts[7] = 1`。scatter 对同一地址的多次写入只保留最后一次，它没有"累加"的语义。第 7 章用 gather/scatter histogram 作为布局与冲突的反例，本节给出三种修正。

### 标量版本与 store 转发

标量参考每读一个字节就对计数器做一次读改写。

```cpp file=scalar.cpp
// 连续两个相同字节读改写同一个计数器：后一次 load 要等前一次 store 转发过来。
Histogram histogram_scalar(Bytes in) {
  Histogram counts{};
  for (const std::uint8_t x : in) {
    ++counts[x];
  }
  return counts;
}
```

GCC 14 把循环体编译成一条内存目标的 `addq $1, (%r8,%rax,8)`。这条指令先读计数器，加 1，再写回。相邻两个字节不同时，两次读改写访问不同地址，CPU 可以重叠执行它们。相邻两个字节相同时，后一次 load 读的正是前一次 store 尚未写入缓存的值。CPU 用 store 转发（store forwarding，第 10 章）把这个值从 store buffer 直接交给 load，但 load 仍要等 store 的数据就绪。于是同一个计数器上的读改写串成一条依赖链，每个字节的耗时至少是一次"转发加加法"的延迟。

均匀分布下，相邻两个字节相等的概率是 1/256，依赖链很短。输入全是同一个字节时，整个输入是一条链。

### 四张私有子表

打破这条链的标准做法是给每个位置分配不同的计数器，最后再归并。

```cpp file=scalar.cpp
// 相邻 4 个字节写 4 张不同的子表，同一张子表上的读改写相隔 4 个字节。
Histogram histogram_scalar4(Bytes in) {
  std::array<Histogram, 4> sub{};
  const std::size_t n = in.size();
  std::size_t i = 0;
  for (; n - i >= 4; i += 4) {
    ++sub[0][in[i]];
    ++sub[1][in[i + 1]];
    ++sub[2][in[i + 2]];
    ++sub[3][in[i + 3]];
  }
  for (; i < n; ++i) {
    ++sub[0][in[i]];
  }
  Histogram counts;
  for (std::size_t k = 0; k < 256; ++k) {
    counts[k] = sub[0][k] + sub[1][k] + sub[2][k] + sub[3][k];
  }
  return counts;
}
```

第 j 个字节写子表 `j mod 4`。输入全是 `0xFF` 时，依赖链从一条变成四条，每条只包含每隔 4 个的字节，四条链可以同时推进。例如 8 个 `0xFF`：`histogram_scalar` 对 `counts[0xFF]` 做 8 次前后相接的读改写，链长 8。`histogram_scalar4` 中字节 0 与 4 读改写 `sub[0][0xFF]`，字节 1 与 5 读改写 `sub[1][0xFF]`，依此类推，得到 4 条长 2 的链，它们访问不同地址，可以重叠执行。每条链内部仍要经过 store 转发。

代价是四张表共 4 × 256 × 8 = 8 KiB，仍在 L1 中，以及最后 1024 次加法的归并。子表个数是一个设计选择。更多子表能拆出更多条链，但表的总大小翻倍，归并也翻倍。我们只测了 4 张，8 张与 16 张留给读者测量。

字母表很小时还有一种做法：对每个类别做一次向量比较，再累加比较结果。256 类需要每块 256 次比较，这个做法不适用于本节的契约。练习 `histogram_nibbles` 在 16 类上实现它。

### 块内冲突检测：AVX-512CD

AVX-512CD（conflict detection）扩展提供 `_mm512_conflict_epi32`。它对 16 个 32 位 lane 中的每个 lane j，把所有编号更小且值相同的 lane k 记在结果 lane j 的 bit k 中。例如前 4 个 lane 的下标是 `{7, 7, 7, 255}`、其余 12 个 lane 互不相同且不等于 7 或 255 时，结果的前 4 个 lane 是 `0b0000`、`0b0001`、`0b0011`、`0b0000`，其余 lane 是 0。

有了这个结果，我们让每组相同下标只由一个 lane 负责写入。选每组的最后一个 lane 最方便。一个 lane 后面若还有相同值，它的编号就出现在后者的结果中。把 16 个结果按位或，得到所有"后面还有相同值"的 lane，取反就是每组的最后一个 lane。最后一个 lane 的结果记下了组内其余全部 lane，所以组的大小是它的 popcount 加 1。下表沿用上例，lane 4..15 的下标互不相同。

| lane | 下标 | conflict 结果 | popcount + 1 | 是否最后一个 |
|---|---|---|---|---|
| 0 | 7 | `0b0000` | 1 | 否（bit 0 出现在 lane 1、2 的结果中） |
| 1 | 7 | `0b0001` | 2 | 否（bit 1 出现在 lane 2 的结果中） |
| 2 | 7 | `0b0011` | 3 | 是 |
| 3 | 255 | `0b0000` | 1 | 是 |
| 4..15 | 各不相同 | `0` | 1 | 是 |

16 个结果按位或是 `0b0011`，取反后的 16 位 mask 是 `0xFFFC`，选中 lane 2..15。lane 2 给 `counts[7]` 加 3，lane 3 给 `counts[255]` 加 1，lane 4..15 各给自己的计数器加 1。被选 lane 的增量之和是 3 + 1 + 12 = 16，等于块中的字节数。

AVX-512F 没有 32 位 lane 的 popcount 指令（它属于 VPOPCNTDQ 扩展）。我们用 `_mm512_permutexvar_epi32` 按 nibble 查表，只依赖 AVX-512F。

```cpp file=x86.cpp
// 每个 32 位 lane 中低 16 位的 popcount。permutexvar 只看下标的低 4 位，
// 所以把 lane 右移 0、4、8、12 位后直接当下标，就是按 nibble 查 16 项表。
__attribute__((target("avx512f"))) __m512i popcount16(__m512i c) {
  const __m512i table = _mm512_setr_epi32(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
  __m512i s = _mm512_permutexvar_epi32(c, table);
  s = _mm512_add_epi32(s, _mm512_permutexvar_epi32(_mm512_srli_epi32(c, 4), table));
  s = _mm512_add_epi32(s, _mm512_permutexvar_epi32(_mm512_srli_epi32(c, 8), table));
  return _mm512_add_epi32(s, _mm512_permutexvar_epi32(_mm512_srli_epi32(c, 12), table));
}
```

`_mm512_permutexvar_epi32(idx, table)` 的 lane j 取 `table[idx[j] & 15]`。conflict 结果只占低 16 位，四次查表恰好覆盖四个 nibble。`0b0011` 的低 nibble 是 3，查表得 2，其余三个 nibble 为 0。

主循环每次处理 16 个字节，把它们拓宽为 32 位下标。

```cpp file=x86.cpp
    for (; end - i >= 16; i += 16) {
      const __m512i idx =
          _mm512_cvtepu8_epi32(_mm_loadu_si128(reinterpret_cast<const __m128i *>(in.data() + i)));
      // conf 的 lane j 中，bit k（k < j）为 1 当且仅当 idx[k] == idx[j]。
      const __m512i conf = _mm512_conflict_epi32(idx);
      // 某个 lane 后面还有相同值，它的编号就出现在后者的 conf 中。
      // 所有 conf 按位或之后取反，剩下的是每组相同值的最后一个 lane。
      const auto last = static_cast<__mmask16>(~_mm512_reduce_or_epi32(conf));
      // 最后一个 lane 的 conf 记下了组内其余全部 lane，组的大小是 popcount + 1。
      const __m512i add = _mm512_add_epi32(popcount16(conf), one);
      // last 中的 lane 下标互不相同，scatter 不会有两个 lane 写同一个计数器。
      const __m512i old = _mm512_mask_i32gather_epi32(zero, last, idx, table, 4);
      _mm512_mask_i32scatter_epi32(table, last, idx, _mm512_add_epi32(old, add), 4);
    }
```

循环体逐行读法如下。`_mm512_cvtepu8_epi32` 把 16 个字节零扩展为 16 个 32 位 lane，例如字节 `0xFF` 变成 255，作为计数表的下标。`_mm512_conflict_epi32` 与 `_mm512_reduce_or_epi32` 算出上表的 conflict 结果与 `last`。`add` 是每个 lane 的 popcount 加 1，只有 `last` 中的 lane 会用到。

`_mm512_mask_i32gather_epi32(zero, last, idx, table, 4)` 对 `last` 中的每个 lane j 读 `table[idx[j]]`，最后的 4 是比例因子，地址为 `table + 4 * idx[j]` 字节，即 `uint32_t` 的大小。未被选中的 lane 不读内存，取第一个参数 `zero` 的值。`_mm512_mask_i32scatter_epi32` 同样只对 `last` 中的 lane 把 `old + add` 写回 `table[idx[j]]`。

正确性由三条事实组成。(i) 每组相同下标恰有一个最后 lane，所以 `last` 中的 lane 下标互不相同，masked scatter 不会丢写。(ii) 被选 lane 的增量之和等于 16，每个字节恰好计入一次。(iii) 下一块的 gather 按程序顺序排在本块的 scatter 之后，x86 保证同一线程的 load 看到之前 store 的值，所以跨块的读改写不会丢失。

Intel 规定 scatter 对重叠地址按 lane 编号从低到高写入。所以去掉 `last`、让 16 个 lane 都写，组内最后一个 lane 写入的 old + 3 仍会留下，我们把 `last` 换成全 1 后测试同样通过。我们保留 `last`，是为了让正确性不依赖这条重叠写入规则，同时每组只写一次。

计数表 `table` 用 32 位元素，这样一次 gather 能取 16 个计数。外层循环每 64 KiB 把它倒进 64 位的 `counts` 一次，32 位计数器因此不会溢出。2^32 - 1 以内的任何倒出间隔都安全。我们取 64 KiB，使 1e5 字节的测试也经过倒出路径。尾部不足 16 个字节时用标量直接加到 `counts`。`histogram_impls()` 用 `cpu::avx512cd()` 检查 AVX-512F 与 CD。

NEON 没有 gather、scatter，也没有 conflict detection。用标量模拟这三步要两两比较 16 个 lane，再逐 lane 读改写，指令数多于 `histogram_scalar4` 每字节一次读改写，所以我们不写 NEON 版本。AArch64 上 `histogram_impls()` 只有 `scalar` 与 `scalar4`。

### 测量

`bench.cpp` 在长 2^16 的输入上测四种分布：(i) 均匀随机，(ii) 90% 是 `0x20`、其余均匀随机，(iii) 全部是 `0xFF`，(iv) `in[i] = 7i mod 256`。第四种在任意 256 个连续字节内互不相同，16 字节的块内没有冲突。均匀随机的一块 16 个字节中，至少有一对相同的概率约为 38%。

下表在本机 Intel Xeon Gold 5418Y（Sapphire Rapids）上测得，GCC 14.2 Release 构建，Google Benchmark 每组重复 10 次，表中是 CPU 时间的中位数，进程用 `taskset` 绑定在一个核上。测量时机器上有其他负载（load average 约 7，共 96 个逻辑 CPU），CPU 频率调节未关闭。在另一个核上重复的一轮中，各组中位数与下表相差至多 15%，波动最大的是均匀分布与 `7i` 两列。

| 实现 | 均匀 (µs) | 90% 相同 (µs) | 全相同 (µs) | `7i` (µs) |
|---|---|---|---|---|
| `scalar` | 31.1 | 144.5 | 166.9 | 30.5 |
| `scalar4` | 24.4 | 43.1 | 45.9 | 24.4 |
| `avx512cd` | 61.3 | 60.0 | 60.8 | 59.5 |

从表中可以读出三个趋势。(i) `scalar` 在 90% 相同时比均匀分布慢 4.6 倍，全相同时慢 5.4 倍。90% 相同时相邻两个字节相等的概率约为 0.9 × 0.9 = 81%，依赖链覆盖了大部分输入。用 `perf stat` 测得测量期间的频率约为 2.79 GHz，全相同时 `scalar` 每字节约 7.1 个周期，这就是每一环"转发加加法"的延迟。

(ii) `scalar4` 在两种偏斜分布下比 `scalar` 快 3.4 至 3.6 倍，全相同时每字节约 1.95 个周期，接近 7.1 的四分之一。四条链并行推进，与上文的推导一致。均匀分布下两者只差 1.27 倍，因为那里本来就没有长链。

(iii) `avx512cd` 的耗时与分布无关，每 16 字节一块约 40 个周期。块内的重复已被合并成一次写入，跨块仍有同一地址的 scatter 到 gather 依赖，但每 16 个字节才一环。它在本机上比两个标量版本都慢。我们没有拆分这 40 个周期中 gather、scatter 与 popcount 各占多少，读者可以用第 9 章的方法测量。

冲突检测在本实验中换来与分布无关的耗时，吞吐量没有提高。计数器更宽、每个元素的计算更多时，例如按 key 对 float 值求和的 group-by，块内合并省下的读改写更多，结论可能不同。我们没有测量这种情形。

## 21.2 LZ 匹配的核心：最长公共前缀

LZ77 类压缩器在每个位置寻找此前出现过的最长重复。match finder 通常分两步。第一步用当前位置开头的几个字节算 hash，从 hash 表中取出以相同 hash 开头的历史位置，这些位置是候选。第二步对每个候选计算它与当前位置的最长公共前缀，保留最长的那个。hash 相同不保证内容相同，所以第二步必须逐字节验证。SIMD 加速的是第二步。

```cpp file=kernels.hpp
// 返回 a 与 b 从头开始相等的字节数，结果不超过 min(a.size(), b.size())。
// 只读 a[0..min) 与 b[0..min)。a 与 b 可以重叠。
using CommonPrefixFn = std::size_t(Bytes a, Bytes b);
```

例如 `a = "abcdef"`、`b = "abcxef"` 时结果是 3。`a = "abc"`、`b = "abcdef"` 时结果是 3，较短一方用完即止。允许重叠是因为 LZ77 的候选可以与当前位置重叠：在 `"abcdabcdabcd"` 中，位置 4 与位置 0 的公共前缀是 8。

AVX-512BW 每次比较 64 个字节，不相等的 lane 在 mask 中置 1。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) std::size_t common_prefix_avx512(Bytes a, Bytes b) {
  const std::size_t n = std::min(a.size(), b.size());
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(a.data() + i);
    const __m512i y = _mm512_loadu_si512(b.data() + i);
    const __mmask64 ne = _mm512_cmpneq_epi8_mask(x, y);
    if (ne != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(ne));
    }
  }
  return i + common_prefix_scalar(a.subspan(i, n - i), b.subspan(i, n - i));
}
```

`_mm512_cmpneq_epi8_mask` 的 bit l 对应第 l 个字节，最低的置位就是本块第一个不相等的位置。例如第一个不同点在 64 时，第一块的 `ne` 为 0，第二块的 `ne` 的 bit 0 为 1，函数返回 64 + 0。循环只在剩余至少 64 个字节时整块读取，尾部交给标量，所以读取范围不越过 `min(a.size(), b.size())`。`ne != 0` 的检查同时保证不对 0 求 `countr_zero`（第 2 章）。

NEON 每次比较 16 个字节，再用第 2 章的 `nibble_mask` 把比较结果转成重复位 mask。

```cpp file=neon.cpp
  for (; n - i >= 16; i += 16) {
    const uint8x16_t eq = vceqq_u8(vld1q_u8(a.data() + i), vld1q_u8(b.data() + i));
    // nibble_mask 中每个相等的 lane 占 4 个 1，取反后每个不等的 lane 占 4 个 1。
    const std::uint64_t ne = ~ch02::nibble_mask(eq);
    if (ne != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(ne)) / 4;
    }
  }
```

`vceqq_u8` 在相等的 lane 输出 `0xFF`。`nibble_mask` 让 lane l 占 bit 4l..4l+3，取反后不相等的 lane 占这 4 位。例如本块只有 lane 5 不同时，`ne` 的 bit 20..23 为 1，`countr_zero(ne) = 20`，除以 4 得 5。NEON 没有直接比较不相等的字节指令，所以我们比较相等再取反。

### 只测核心不够

核心的加速比不等于压缩器的加速比。LZ 解析中的公共前缀多数很短，候选很多时，沿 hash 链跳到历史位置的访存会成为主要开销。我们因此写了一个贪心 LZ77 解析器 `lz_greedy`，它把公共前缀函数当作参数。

```cpp file=scalar.cpp
      std::int64_t c = head[hash4(in.data() + i)];
      // hash 相同不保证内容相同，每个候选都要用 prefix 验证。
      for (unsigned k = 0; k < max_candidates && c >= 0; ++k) {
        const auto pos = static_cast<std::size_t>(c);
        if (i - pos > lz_window) {
          break;
        }
        ++s.candidates;
        // 候选在 i 之前，in[pos..) 可以与 here 重叠，对应 LZ77 的重叠复制。
        best = std::max(best, prefix(in.subspan(pos), here));
        c = prev[pos];
      }
```

`head` 保存每个 hash 值最近的位置，`prev[p]` 保存与 p 同 hash 的上一个位置，两者构成 hash 链。每个位置沿链至多验证 `max_candidates` 个候选，候选距离不超过 64 KiB，匹配长度不超过 258。最长匹配不短于 4 时输出一个 match，否则输出一个 literal。`LzStats` 记录候选数、match 数、匹配字节数与 literal 数，并按"literal 1 字节、match 3 字节、每个 token 1 个标志位"估计编码大小。这个大小只是粗略模型，它用来比较不同参数下的压缩率。

`lz_greedy` 的结果只取决于输入与 `max_candidates`，与公共前缀函数的实现无关。测试 `Ch21.LzGreedySameStatsForAllPrefixImpls` 检查这一点。

`bench.cpp` 用 32 个随机词（词长 2 至 8）拼成 256 KiB 的文本，在三种链深度下运行 `lz_greedy`，并单独测两个相同缓冲上的公共前缀核心。测量条件与 histogram 相同。表中的候选数按每输入字节计，压缩率是输入长度除以估计的编码大小。

| 链深度 | 候选/字节 | 平均匹配长度 | 压缩率 | `scalar` (ms) | `avx512` (ms) | 加速比 |
|---|---|---|---|---|---|---|
| 1 | 0.15 | 6.6 | 2.09 | 1.26 | 1.18 | 1.07 |
| 8 | 0.98 | 8.1 | 2.59 | 3.62 | 2.17 | 1.67 |
| 64 | 4.81 | 11.7 | 3.73 | 12.13 | 9.14 | 1.33 |

只测核心时，两个长 4096 的相同缓冲上 `avx512` 比 `scalar` 快 28 倍（53.2 ns 对 1502 ns）。长 16 时 `avx512` 没有完整的块，反而慢 17%（12.2 ns 对 10.4 ns）。

放进解析器后，加速比降到 1.07 至 1.67。我们给 `lz_greedy` 传入一个计数的公共前缀函数，三种链深度下每个候选的公共前缀平均都约为 6.4 个字节，不足 16 字节的占 99.5%，没有一个达到 64 字节。核心几乎总在第一块就返回。

再用 `perf stat` 对单独编译的驱动程序计数，得到两个解释。(i) 链深度 8 时，`scalar` 每次解析约有 14.1 万次分支误预测，`avx512` 约 3.4 万次。标量循环在一个无法预测的长度处退出，AVX-512 版本每个候选只有一次可预测的块判断。(ii) 链深度 64 时，两个版本的 L1 数据缓存未命中数都约为每个候选 1 次，与公共前缀的实现无关。我们推测它们来自沿 `prev` 链的跳转与 64 KiB 窗口中分散的候选位置，没有进一步拆分。链深度从 8 增加到 64 时，加速比从 1.67 降到 1.33，与访存份额增大的解释相符。

更深的链提高压缩率，代价是链深度从 1 增加到 64 时每字节的候选数增长约 31 倍。测 match finder 时，候选数、平均匹配长度与压缩率要和耗时一起报告。只报告核心的加速比会把 28 倍误当成压缩器的收益。输入或窗口超出 L2 时访存的份额会更大，我们没有测量这种情形。

## 21.3 设计说明：编辑距离与序列比对

**问题。** 单位代价的 Levenshtein 距离是把字符串 s（长 m）变成 t（长 n）所需的最少插入、删除与替换次数。动态规划表 D 满足 `D[i][0] = i`、`D[0][j] = j`，以及 `D[i][j] = min(D[i-1][j] + 1, D[i][j-1] + 1, D[i-1][j-1] + (s[i] != t[j]))`。例如 `"kitten"` 与 `"sitting"` 的距离是 3。序列比对（例如 Smith-Waterman 局部比对）沿用同样的表，但换成替换矩阵与 gap 罚分，并对每个单元再与 0 取最大值。不同的计分模型是不同的契约。

**依赖图。** 下图左边是一个单元的三条依赖，右边给 4 × 4 表中每个单元标上 `i + j`。图是示意，不对应源文件。

```
D[i-1][j-1]  D[i-1][j]          t1  t2  t3  t4
          ↘     ↓           s1   2   3   4   5
D[i][j-1]  →  D[i][j]       s2   3   4   5   6
                            s3   4   5   6   7
                            s4   5   6   7   8
```

标号相同的单元构成一条反对角线，它们之间没有依赖。第 d 条反对角线只依赖第 d - 1 条（左、上）和第 d - 2 条（左上）。4 × 4 的表有 7 条反对角线，宽度依次是 1、2、3、4、3、2、1，平均每条只有 16 / 7 ≈ 2.3 个单元。

**并行维度。** 一条长序列有三种做法。(i) 反对角线波前：把一条反对角线放进一个向量。表按反对角线倾斜存储后，左邻居与上邻居分别是上一条反对角线错开 0 个或 1 个 lane。两端的反对角线很短，lane 利用率低。(ii) 条带布局（striped）：把 s 分成 p 段，lane k 负责第 k 段。同一列内的纵向依赖在段内变成"同一 lane、上一个向量"，跨段处变成整个向量移动一个 lane。gap 跨段传播时还需要一个修正循环。(iii) 位向量算法（Myers 1999）：单位代价下相邻单元之差只能是 -1、0、+1，一列的纵向差可以用两个 m 位的位向量表示。一列只需十几次按位运算和一次整数加法，加法的进位链吸收了列内的纵向依赖。m ≤ 64 时一列一个字。

批量多条短序列则是第四个维度：每个 lane 负责一对互不相关的字符串，lane 之间没有依赖，代价是先转成 SoA 布局，长度不同的对要用 mask 或 padding 补齐。

**正确性契约。** 返回单位代价距离，字符按字节比较。8 位 lane 中的距离在 255 处饱和或回绕，所以契约要写明长度上限，超过时换 16 位 lane。位向量算法的长度上限是一个字的位数，超过时要处理跨字进位。

**反例输入。** 空串（距离等于另一串的长度），两串相同（距离 0），两串没有公共字符（距离等于较长的长度），一长一短（反对角线宽度极不均匀），长度 63、64、65（位向量的字边界），距离超过 255（8 位 lane 溢出）。

**测量计划。** 一条 10^4 × 10^4 的长序列对上比较标量、反对角线与位向量三种实现。10^5 对长度不超过 32 的短序列上比较标量与"每 lane 一对"。两组都报告每秒更新的单元数，批量那一组还要单独报告 SoA 转换的耗时。

## 21.4 设计说明：Hash、CRC 与密码周边

**问题。** 对一条消息计算 hash 或 CRC-32，或者对大量短 key 计算 hash（第 19 章）。

**依赖图。** 单条消息的 hash 是一条链：`h[k+1] = f(h[k], block[k])`，每块都要等上一块的状态。多条消息是多条互不相关的链。

**并行维度。** (i) 多条独立消息占据不同 lane。例如 16 条等长消息，lane k 处理第 k 条，每一步 16 条链同时推进一环。长度不同的消息要按长度分组，或者用 mask 让已结束的 lane 空转。

(ii) 单条消息内部只能靠代数分解。CRC 是 GF(2) 上的多项式取模：消息对应多项式 M(x)，CRC 是 M(x) · x^32 mod P(x)，再加上初值与终值异或。

取模对异或是线性的，所以 `(A · x^k ⊕ B) mod P = ((A · (x^k mod P)) ⊕ B) mod P`。按这条规则可以把前面 128 位的部分和乘上常数 `x^k mod P`，再异或进 k 位之后的数据。这个乘法就是第 6 章的无进位乘法（CLMUL）。几路折叠可以同时进行，最后用 Barrett 约简得到 32 位结果。这里的拼接与约简规则都需要证明，位反转（reflected）约定也要逐项对齐。

下面用一个 3 次多项式演示这条规则。取 P = x^3 + x + 1（二进制 `1011`），消息 `11100` 写成 A · x^3 ⊕ B，其中 A = `11`、B = `100`。直接取模时，`11100 ⊕ 10110 = 01010`，`1010 ⊕ 1011 = 0001`，余数为 1。按规则先算常数 x^3 mod P = x + 1 = `011`，A 与它的无进位乘积是 `11 ⊕ 110 = 101`，异或 B 得 `001`，取模仍是 1。5 位的消息变成了 3 位。CRC-32 的折叠对 128 位的块做同样的事，高位部分乘上常数后异或进后面的数据，待处理的长度每步减少一块。

**正确性契约。** CRC 要写明多项式（CRC-32 为 `0x04C11DB7`，反转形式 `0xEDB88320`）、初值 `0xFFFFFFFF`、输入输出是否反转、终值异或 `0xFFFFFFFF`。检查值：`"123456789"` 的 CRC-32 是 `0xCBF43926`。

密码相关代码还有恒定时间契约：执行时间与访存地址都不依赖秘密。无分支不等于恒定时间。按秘密查表会通过缓存泄漏下标，AES 的 T 表实现是经典例子。部分 CPU 上除法等指令的延迟依赖操作数，编译器也可能把无分支的选择重新编译成分支。学习实验不替代审计过的密码库。

**反例输入。** 空消息，1 字节，长度 15、16、17 与不是折叠宽度整数倍的长度，全零消息，起始地址不对齐。初值为 0 时，在消息前面添加零字节不改变 CRC，全零消息因此能发现漏掉初值的实现。多消息版本要测一条长消息与许多短消息混合。

**测量计划。** 单条消息在 64 B、4 KiB、1 MiB 下报告字节吞吐量。多消息版本同时报告总吞吐量与单条消息的延迟。计时只能否定恒定时间，不能证明它。统计检验（例如对两类秘密输入的耗时做 t 检验）发现差异时说明有泄漏，没有发现差异不构成证明。

## 21.5 设计说明：协议包、树与图

**问题。** 解析网络包头，例如 IPv4 与 TCP。字段按网络字节序（大端）存放，有位域（IPv4 首字节的版本号与首部长度各占一个 nibble），有可选字段，首部长度可变。另一类问题是树与图上的查询，例如 B 树查找。

**依赖图。** 一个包内，TCP 首部的位置由 IPv4 首部长度字段决定，后续字段的地址依赖前面字段的值。一次树查找中，下一层节点的地址依赖本层的比较结果，每层可能是一次缓存未命中。两者都是单条路径上的地址依赖链。

**并行维度。** (i) 批量把同类包放在一起。先分类（第 4 章），再按类别生成 selection vector（第 19 章），每一类用同一条代码路径处理，lane 之间没有分支差异。固定偏移的字段可以按 SoA 抽取。(ii) 多个独立查询交错执行。每轮让 k 个查询各前进一层，k 次缓存未命中同时在途，单条路径的延迟被其他查询的工作掩盖。k 个查询可以占据 k 个 lane，用 gather 读节点，也可以用标量交错加预取。结构越不规则，批处理与数据布局带来的收益越大，替换算术指令的收益越小。

**正确性契约。** 每个包的解析结果与标量解析器相同，与批内其他包无关。长度字段超出缓冲区、IPv4 首部长度小于 5 等畸形包要被标记，不能越界读。结果顺序要么与输入相同，要么附带原始下标。

**反例输入。** 截断的包，首部长度取最大值 15（带 40 字节选项），两种包类型严格交替（批内分类效果最差），某个查询的路径特别深，所有查询都是同一个 key（gather 全部落在同一条 cache line）。

**测量计划。** 吞吐量之外，测量每个请求从到达到完成的时间，其中包括等待批次凑满的排队时间。批大小取 1、8、32、128，报告中位数与 p99 延迟。批越大，吞吐量通常越高，排队时间也越长。树查询报告每秒查询数随交错个数 k 的变化，树的大小分别放在 L1、L2、LLC 与内存中。

## 21.6 设计说明：图像格式与 bitshuffle

**问题。** (i) packed pixel 转换，例如 RGB24 转 RGBA32，或者 RGBA 转灰度 `Y = (77R + 150G + 29B) >> 8`。三个权重之和是 256，是 BT.601 系数 0.299、0.587、0.114 乘 256 后的近似。计算要先把 u8 拓宽为 u16，乘加、移位后再饱和收窄。(ii) bitshuffle：把一组 w 位元素看作位矩阵并转置，使所有元素的第 k 位连续存放。

**依赖图。** 像素之间没有依赖。难点在布局：RGB24 是 AoS，每个像素 3 字节，而逐 lane 计算需要按通道分开的 SoA。64 字节不是 3 的倍数，一块含 21⅓ 个像素。

**并行维度。** 像素占据 lane。NEON 的 `vld3q_u8` 一条指令读 48 字节并按通道拆成三个向量。例如内存中是 `R0 G0 B0 R1 G1 B1 … R15 G15 B15`，读入后 `val[0]` 是 `R0..R15`，`val[1]` 是 `G0..G15`，`val[2]` 是 `B0..B15`。`vst4q_u8` 做反方向的事，把四个通道向量交织成 `R0 G0 B0 A0 R1 …` 写回，RGB24 转 RGBA32 只需在两者之间补一个全 255 的 alpha 向量。x86 没有结构化访存，要用 `vpshufb` 在 128 位子块内选字节，再用 `vpermb` 或 `vpermt2b` 跨子块排列（第 3 章）。同一个任务在两种 ISA 上的成本落在不同指令上。bitshuffle 是第 17 章转置的一个应用。相邻元素数值接近时，例如缓慢变化的传感器读数，各元素的高位几乎相同，转置后高位平面出现长串相同的字节，后续压缩器容易利用这种冗余。

**正确性契约。** 灰度转换要写明舍入方式（直接截断，或移位前加 128 就近舍入）、饱和行为与 alpha 通道的处理。bitshuffle 是一个置换，契约要给出逆变换，并写明元素个数不是 8 的倍数时尾部如何处理。

**反例输入。** 全 255 像素（77 × 255 + 150 × 255 + 29 × 255 = 65280，16 位中间结果不溢出，这个上界需要在契约中写出），全 0，一行像素数乘 3 不是 48 或 64 的倍数，元素个数为奇数的 bitshuffle 输入，随机数据（bitshuffle 无益，压缩后可能更大）。

**测量计划。** 像素转换报告每秒像素数。bitshuffle 要测预处理加压缩的总时间与压缩率，并与直接压缩对照，分别在缓慢变化的传感器数据与随机数据上测量。只报告转置本身的速度不能说明它是否值得。

## 21.7 设计说明：数值专题与特殊指令

**问题。** 矩阵乘 `C += A · B`（GEMM），向量数学函数（倒数、exp），以及 IFMA、VNNI、GFNI 等专用指令。

**依赖图。** GEMM 中每个 `C[i][j]` 是沿 k 的一条 FMA 归约链，不同的 `(i, j)` 互不相关。倒数的 Newton 迭代 `x' = x · (2 - a · x)` 每步是一条短链，不同元素之间独立。

**并行维度。** (i) GEMM 的 register blocking：在寄存器中保留 C 的一个 mr × nr 子块，例如 6 行 × 32 个 float，共 12 个 zmm 累加器。每个 k 步读 B 的两个向量、广播 A 的 6 个元素，做 12 次 FMA，读入的数据被复用 6 或 2 次。累加器个数至少要等于 FMA 延迟乘每周期可发射的 FMA 数，例如延迟 4 个周期、每周期 2 条时至少 8 个（第 8 章）。更大的复用要靠缓存分块，使 A 与 B 的子块留在各级缓存中（缓存层级与容量见第 10 章）。

(ii) 向量数学函数让元素占据 lane。倒数先用估计指令，再做 Newton 迭代。`_mm512_rcp14_ps` 的相对误差小于 2^-14，一步迭代后误差约平方为 2^-28，超出 float 的 24 位精度，但结果不保证正确舍入。NEON 的 `vrecpeq_f32` 约 8 位精度，`vrecpsq_f32` 计算 `2 - a · x`，需要两步。exp 用 range reduction：`e^x = 2^k · e^r`，`k = round(x / ln 2)`，`|r| ≤ ln 2 / 2`，再用多项式逼近 `e^r`。ln 2 拆成高低两部分，使 `k · ln2_hi` 精确。误差界是多项式逼近误差与各步舍入误差之和。

(iii) 专用指令。IFMA 的 `vpmadd52luq` 取每个 64 位 lane 的低 52 位相乘，把 104 位乘积的低 52 位加到 64 位累加器上（`huq` 取高 52 位），面向以 2^52 为基的大整数。VNNI 的 `vpdpbusd` 在每个 32 位 lane 中把 4 个 u8 × s8 乘积相加并累加到 s32 上。GFNI 的 `vgf2p8affineqb` 对每个字节做 GF(2) 上的 8 × 8 位矩阵乘再异或常数，`vgf2p8mulb` 做模 x^8 + x^4 + x^3 + x + 1 的 GF(2^8) 乘法。

**正确性契约。** 专用指令先写数学契约，再确认数据宽度、符号与饱和/舍入行为。`vpdpbusd` 的两个乘数中，前一个按无符号字节解释，后一个按有符号字节解释。两者对调后，不小于 128 的字节会得到错误结果。VNNI 之前的 `vpmaddubsw` 序列在 16 位中间结果上饱和（255 × 127 × 2 = 64770 > 32767），`vpdpbusd` 不饱和，带 `s` 后缀的 `vpdpbusds` 在 32 位上饱和。

浮点函数要声明最大 ulp 误差与 NaN、无穷、subnormal 的行为（第 1 章）。GEMM 改变了求和顺序，测试要么用整数值的 float 逐位比较，要么用与 k 成比例的误差界。

**反例输入。** GEMM 的 m = 7、n = 17、k = 1 等不是分块整数倍的尺寸。exp 在 x > 88.72 时上溢，x < -87.34 时结果进入 subnormal，以及 NaN 与正负无穷。倒数的输入 0、subnormal 与很大的数。VNNI 的 u8 = 255 与 s8 = -128，四个乘积之和为 -130560。IFMA 的输入在 52 位以上有置位，这些位必须被忽略。

**测量计划。** GEMM 报告 GFLOP/s 随矩阵尺寸的变化，并比较 1、4、8、12 个累加器。向量数学函数同时报告吞吐量与最大 ulp 误差。float 只有 2^32 个位模式，单参数函数的误差可以穷举。专用指令与等价的通用指令序列对照，例如 `vpdpbusd` 对照 `vpmaddubsw` 加 `vpmaddwd`，并把数据转换成指令所需宽度的开销算进去。

## 测试

`test.cpp` 中每个测试遍历 `*_impls()`，与标量参考对照。

- `Ch21.HistogramDistributions` 用五种分布：bench 的四种，加上只有三个值的小字母表，使一块 16 个字节中出现多组重复。长度取 0..200，覆盖 4 字节与 16 字节分组的全部余数，另取 1e5，跨过 64 KiB 的倒出边界。`HistogramSmallExample` 检查 `{7, 7, 7, 255}`，`HistogramConflictBlock` 把它补成一个 16 字节的块，使 `avx512cd` 走向量路径并得到 21.1 节表中的结果。
- `Ch21.HistogramGuardPage` 让长 0..70 的输入贴着保护页。
- `Ch21.CommonPrefixEqualAndFirstByte` 在长度 0..200 上检查完全相等与首字节不同。`CommonPrefixMismatchPositions` 把不同点放在 15/16/17、31/32/33、63/64/65、127/128/129 等位置，并交换参数顺序。`CommonPrefixUnequalLengths` 让 a 是 b 的前缀。
- `Ch21.CommonPrefixGuardPage` 让 a 与 b 各自贴着一个保护页，长度 0..130，分别检查完全相等与最后一个字节不同。
- `Ch21.LzGreedyExample` 检查 `"abcdabcdabcd"`：4 个 literal、1 个长 8 的 match、1 个候选、估计编码 8 字节。`LzGreedySameStatsForAllPrefixImpls` 检查不同公共前缀实现给出相同的统计量，且 literal 数加匹配字节数等于输入长度。

```sh
./build/release/labs/21_advanced_topics/ch21_test --gtest_filter='Ch21.*'
```

NEON 实现已在 qemu 下验证正确性。qemu 的运行时间不反映任何真实 CPU 的性能。

## 练习

#### 练习 `histogram_nibbles`（推荐）

在 `exercises.cpp` 中实现 `histogram_nibbles_scalar` 与本机的 `histogram_nibbles_avx512` 或 `histogram_nibbles_neon`，统计每个字节高 nibble（`x >> 4`）的 16 类直方图。16 类可以用 21.1 节提到的直接比较：每块先算出高 nibble，再对每个类别 c 做一次字节比较，把比较结果累加到第 c 个 8 位累加器向量上。NEON 的比较结果是 `0xFF`，`vsubq_u8(acc, eq)` 等于加 1。AVX-512 可以用 `_mm512_mask_add_epi8`。8 位 lane 每块至多加 1，所以至多累加 255 块就要倒出一次（第 1 章），AVX-512 用 `_mm512_sad_epu8` 求和，NEON 用 `vaddlvq_u8`。

实现时有三处细节。(i) AVX-512 没有 8 位 lane 的移位，高 nibble 用 `_mm512_and_si512(_mm512_srli_epi16(x, 4), _mm512_set1_epi8(0x0F))` 得到：16 位移位会把高字节的低位移进低字节的高 nibble，`& 0x0F` 把它清掉。NEON 直接用 `vshrq_n_u8(x, 4)`。(ii) `_mm512_mask_add_epi8(acc, m, acc, one)` 只在 mask 位为 1 的 lane 加 1，其余 lane 保持 `acc`。(iii) `_mm512_sad_epu8(acc, zero)` 把每 8 个字节的和放进一个 64 位 lane，再用 `_mm512_reduce_add_epi64` 相加。`vaddlvq_u8` 把 16 个字节加成一个 16 位和，至多 16 × 255 = 4080，不会溢出。测试 `Ch21Exercise.HistogramNibbles` 用 1e5 个 `0xFF` 检查倒出的轮数。

#### 练习 `batch_vs_single`（思考）

为什么单条任务难以并行时，批量独立任务可能有效。代价是什么。

答案：单条任务内部存在递推，例如 hash 的状态链或树查找的地址链，但不同任务之间没有依赖。多个 lane 或交错调度可以用这些任务供应独立的工作。代价是排队等待批次凑满、转换成 SoA 等布局的开销，以及单个请求的延迟变长。

#### 练习 `three_costs`（思考）

为本章任一方向各列出一项算法成本、表示转换成本与系统成本。

答案示例（21.2 的 LZ）：算法成本是候选验证次数，21.2 节的测量中链深度从 8 增加到 64 时每字节候选数从 0.98 增加到 4.81。表示转换成本是建立与维护 hash 链。系统成本是沿链访问历史位置的缓存未命中，以及输出编码的写入。答案应针对所选任务具体化。

#### 练习 `design_note`（延伸）

从 21.3 至 21.7 中选一个方向，写一页设计说明，包含问题、依赖图、并行维度、正确性契约、反例输入和测量计划，再实现一个原型。原型至少要有标量参考、一个 SIMD 版本，以及覆盖反例输入的差分测试。测量结果要附带本章 21.1 与 21.2 那样的条件说明。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 块内冲突检测 | `_mm512_conflict_epi32`（CD） | 无 |
| 字节拓宽为 32 位下标 | `_mm512_cvtepu8_epi32` | 本章未用 |
| 带 mask 的 gather / scatter | `_mm512_mask_i32gather_epi32` / `_mm512_mask_i32scatter_epi32` | 无 |
| 按 nibble 查 16 项表 | `_mm512_permutexvar_epi32` | 本章未用 |
| 横向按位或 | `_mm512_reduce_or_epi32` | 本章未用 |
| 字节不相等 | `_mm512_cmpneq_epi8_mask`（结果为 mask） | `vceqq_u8` 后取反 |
| 首个不相等位置 | `std::countr_zero(mask)` | `std::countr_zero(~nibble_mask(eq)) / 4` |

## 延伸阅读

- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html)：查 `_mm512_conflict_epi32` 的位定义，以及 gather、scatter 对重叠地址的写入顺序。
- [Intel 64 and IA-32 Architectures Optimization Reference Manual](https://www.intel.com/content/www/us/en/developer/articles/technical/intel64-and-ia32-architectures-optimization.html)：AVX-512 一章用冲突检测实现 histogram，与 21.1 节的做法可以对照。
- G. Myers, "A fast bit-vector algorithm for approximate string matching based on dynamic programming", *Journal of the ACM* 46(3), 1999：21.3 节位向量算法的原始论文。
- M. Farrar, "Striped Smith–Waterman speeds database searches six times over other SIMD implementations", *Bioinformatics* 23(2), 2007：条带布局与跨段修正循环。
- V. Gopal 等, "Fast CRC Computation for Generic Polynomials Using PCLMULQDQ Instruction", Intel 白皮书, 2009：CRC 折叠常数与 Barrett 约简的推导。
- [BearSSL: Constant-Time Crypto](https://www.bearssl.org/constanttime.html)：列举无分支代码仍会泄漏时间信息的几类原因。
- [bitshuffle](https://github.com/kiyo-masui/bitshuffle)：bitshuffle 的参考实现，README 说明了它与 LZ4、Zstandard 组合使用的方式。
- K. Goto, R. van de Geijn, "Anatomy of high-performance matrix multiplication", *ACM TOMS* 34(3), 2008：GEMM 的 register blocking 与缓存分块。
- [Zstandard](https://github.com/facebook/zstd)：`lib/compress/zstd_lazy.c` 中的 hash 链 match finder，可以对照 21.2 节的 `lz_greedy`。
