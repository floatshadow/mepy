# 第 16 章 · 子串与多模式匹配

子串匹配要回答"模式 p 在文本中的哪些位置出现"。朴素算法在每个起点上逐字节比较，长度为 n 的文本、长度为 m 的模式最坏需要约 nm 次比较。SIMD 版本把匹配拆成两步：先用很少的向量比较排除绝大多数起点，留下候选（candidate），再对每个候选做完整比较，即验证（verification）。第一步叫预筛选（prefilter），它只需要回答"这个起点可能匹配吗"，可以有假阳性（false positive），不能漏掉真匹配。

本章实现一个两位置预筛选器，分别映射到 AVX-512BW 与 NEON。随后讨论偏移的选择和全相同字符这类对抗输入，设计一个候选密度阈值，在候选过多时回退到位并行的 Shift-And。最后用文字说明正则表达式匹配为什么需要分解。练习 `multi_pattern` 把同一方法推广到多个模式，它是第 23 章项目 C（23.4 节）的起点。

先修：第 2 章（mask、`emit_positions` 与 `nibble_mask`）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、各实现的声明、`find_all_impls()`、候选密度阈值、测试输入生成器 |
| `scalar.cpp` | 朴素参考、Shift-And、候选计数、类英文文本生成器 |
| `x86.cpp` | AVX-512BW 两位置预筛选 |
| `neon.cpp` | NEON 两位置预筛选 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 各实现与朴素参考的差分测试、候选密度实验、保护页测试 |
| `bench.cpp` | 普通文本与对抗输入上三种算法的耗时 |

```sh
cmake --build --preset release && ./build/release/labs/16_matching/ch16_test
./build/release/labs/16_matching/ch16_bench
```

## 16.1 契约与朴素参考

本节固定契约，后面每个实现都与朴素参考逐项对照。契约要说清三种边界：空模式、模式比文本长、重叠匹配。

```cpp file=kernels.hpp
// 返回 pattern 在 text 中所有匹配的起点 i（text[i..i+m) == pattern），递增，保留重叠。
// 合法起点满足 i + m <= n。m = 0 时返回 0..n 全部 n+1 个位置，m > n 时返回空。
// 实现只读 text[0..n) 与 pattern[0..m)。
using FindAllFn = std::vector<std::size_t>(Bytes text, Bytes pattern);
```

合法起点共 n − m + 1 个。空模式在每个起点都匹配，包括 i = n，所以结果有 n + 1 项，这与 `std::string_view::find("")` 在每个位置都成功的约定一致。例如在 `"abc"` 中找空模式得到 {0, 1, 2, 3}，在 `"ab"` 中找 `"abc"` 得到空集。保留重叠意味着在 `"aaaa"` 中找 `"aa"` 得到 0、1、2 三个起点。匹配后跳过已匹配部分的做法只得到 0、2，不符合契约。

朴素参考逐个起点比较。我们把它写成"追加到 `out`"的形式，因为原生实现要用它处理尾部，结果需要加上尾部的起始偏移：

```cpp file=scalar.cpp
void find_all_scalar_into(Bytes text, Bytes pattern, std::size_t base,
                          std::vector<std::size_t> &out) {
  const std::size_t n = text.size();
  const std::size_t m = pattern.size();
  if (m > n) {
    return;
  }
  // 合法起点 i = 0..n-m。m = 0 时内层循环不执行，每个起点都匹配。
  for (std::size_t i = 0; i + m <= n; ++i) {
    std::size_t j = 0;
    while (j < m && text[i + j] == pattern[j]) {
      ++j;
    }
    if (j == m) {
      out.push_back(base + i);
    }
  }
}
```

`m > n` 的提前返回保证 `n - m` 不会回绕。循环条件 `i + m <= n` 直接写出合法起点的定义。内层循环在第一个不等的字节停下，`j == m` 表示全部相等。`find_all_scalar` 只是以 `base = 0` 调用它的包装。在 `"ababa"` 中找 `"aba"`：起点 0 比较 3 个字节成功，起点 1 第一个字节 `b ≠ a` 失败，起点 2 成功，结果是 {0, 2}。

## 16.2 两位置预筛选

本节给出预筛选的定义和正确性论证。它是 SIMD 子串搜索的标准做法：选模式中的两个偏移 a、b，一次检查许多起点在这两个位置上的字节。

对起点 i，条件 C(i) 是 `text[i+a] == p[a]` 且 `text[i+b] == p[b]`。若起点 i 是匹配，那么 `text[i..i+m)` 与 p 逐字节相等，特别地在偏移 a 与 b 上相等，C(i) 成立。所以 C 是匹配的必要条件，预筛选不会漏掉任何匹配。C(i) 成立而 i 不是匹配的情形就是假阳性，它让验证白做一次，但验证会拒绝它，最终答案不变。

我们的基础版本取 a = 0、b = m − 1，即首尾两个字节。在向量上，"对一批起点 i 检查 `text[i+a] == p[a]`"就是把 `text[i+a..i+a+W)` 读进一个寄存器，与广播的 `p[a]` 逐字节比较，lane k 对应起点 i + k。两个比较结果相与，得到这一批起点的候选位图。

例如在 `"abracadabra"` 中找 `"aca"`，m = 3，a = 0，b = 2，合法起点是 0..8。下表逐列列出两个位置上的字节、两个比较的结果与它们的与：

| i | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| `text[i]` | a | b | r | a | c | a | d | a | b |
| `text[i+2]` | r | a | c | a | d | a | b | r | a |
| `text[i] == 'a'` | 1 | 0 | 0 | 1 | 0 | 1 | 0 | 1 | 0 |
| `text[i+2] == 'a'` | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 0 | 1 |
| 候选 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 0 | 0 |

候选是起点 3 和 5。验证只需比较中间的 `text[i+1]` 与 `p[1] = 'c'`：起点 3 处是 `c`，匹配。起点 5 处是 `d`，这是一个假阳性。9 个起点中只有 2 个进入验证。

边界要以起点为单位推导。设块宽为 W 个起点。处理起点 i..i+W−1 时，第一个 load 读 `text[i..i+W)`，第二个 load 读 `text[i+b..i+b+W)`。b ≥ 0，第二个窗口的末端不早于第一个，所以只需检查第二个。它在范围内当且仅当 i + b + W ≤ n，即 i + W ≤ n − b = n − m + 1。这个条件与"这一块的起点全部合法"相同。所以整块条件写作"剩余起点数 ≥ W"，不足一块的起点交给标量参考。

例如 n = 100、m = 10、W = 64，合法起点有 91 个。第一块 i = 0 读 `text[9..73)`，在范围内。第二块若照常执行，第二个 load 读 `text[73..137)`，越过末尾 37 个字节。"先宽 load，再把无效起点从位图中去掉"的写法不成立：越界发生在 load 本身，与之后是否使用这些 lane 无关。我们让剩下的 27 个起点走标量路径。masked load 能把尾部也留在向量中，第 22 章讨论这种方案。

## 16.3 AVX-512：每块 64 个起点

本节把 16.2 节的定义映射到 AVX-512BW。每块 64 个起点，两次 `_mm512_cmpeq_epi8_mask` 直接产生两个 `__mmask64`，按位与就是候选位图。代码用到三个 intrinsic：`_mm512_set1_epi8(c)` 把字节 c 复制到全部 64 个 lane，`_mm512_loadu_si512` 从任意地址读 64 字节（不要求对齐），`_mm512_cmpeq_epi8_mask(x, y)` 逐字节比较，结果的 bit k 为 1 当且仅当 x 与 y 的第 k 个字节相等。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) std::vector<std::size_t>
find_all_avx512(Bytes text, Bytes pattern) {
  const std::size_t n = text.size();
  const std::size_t m = pattern.size();
  if (m == 0 || m > n) {
    return find_all_scalar(text, pattern);
  }
  const std::size_t b = m - 1;
  const std::size_t starts = n - b; // 合法起点 0..n-m 的个数
  const std::uint8_t *t = text.data();
  const __m512i first = _mm512_set1_epi8(static_cast<char>(pattern[0]));
  const __m512i last = _mm512_set1_epi8(static_cast<char>(pattern[b]));
  std::vector<std::size_t> out;
  std::size_t candidates = 0;
  std::size_t i = 0;
  // 起点 i..i+63 都合法，当且仅当 i + 64 <= starts，即 i + b + 64 <= n。
  // 这个条件同时保证两次 load 都不越过 text 末尾。
  for (; starts - i >= 64; i += 64) {
    const __mmask64 eq0 = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(t + i), first);
    const __mmask64 eq1 = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(t + i + b), last);
    std::uint64_t cand = eq0 & eq1; // bit k 对应起点 i + k
    if (m <= 2) {
      // 两个位置覆盖了整个模式，候选就是匹配，不需要验证。
      const std::size_t k = out.size();
      out.resize(k + 64);
      out.resize(k + ch02::emit_positions(cand, i, out.data() + k));
      continue;
    }
    candidates += static_cast<std::size_t>(std::popcount(cand));
    while (cand != 0) {
      const std::size_t j = i + static_cast<std::size_t>(std::countr_zero(cand));
      // 首尾两个字节已经相等，只比较中间 m - 2 个字节。
      if (std::memcmp(t + j + 1, pattern.data() + 1, m - 2) == 0) {
        out.push_back(j);
      }
      cand &= cand - 1;
    }
    if (should_fallback(candidates, m, i + 64)) {
      // Shift-And 从 i + 64 重新开始，找出所有起点 >= i + 64 的匹配。
      shift_and_into(text.subspan(i + 64), pattern, i + 64, out);
      return out;
    }
  }
  // 剩余不足一块的起点 i..n-m 交给标量参考。
  find_all_scalar_into(text.subspan(i), pattern, i, out);
  return out;
}
```

函数先把 m = 0 与 m > n 交给朴素参考，这两种情形不读 text 的任何字节。之后 `starts = n - b` 是合法起点数，至少为 1。循环条件 `starts - i >= 64` 是 16.2 节的整块条件，写成减法避免 `i + 64` 的加法溢出。

循环体读两个 64 字节窗口，起点相差 b。`eq0` 的 bit k 表示 `text[i+k] == p[0]`，`eq1` 的 bit k 表示 `text[i+k+b] == p[b]`。下表列出每一位比较的字节：

| `cand` 的位 | bit 0 | bit 1 | … | bit 63 |
|---|---|---|---|---|
| 起点 | i | i + 1 | … | i + 63 |
| `eq0` 比较 | `text[i]` 与 `p[0]` | `text[i+1]` 与 `p[0]` | … | `text[i+63]` 与 `p[0]` |
| `eq1` 比较 | `text[i+b]` 与 `p[b]` | `text[i+b+1]` 与 `p[b]` | … | `text[i+b+63]` 与 `p[b]` |

同一列的两个比较属于同一个起点，所以两个 mask 可以直接相与，相与后 bit k 仍对应起点 i + k。

m ≤ 2 时首尾两个位置就是整个模式，候选即匹配，我们复用第 2 章的 `emit_positions` 把位图展开为位置。`emit_positions(cand, i, dst)` 按从低到高的顺序，把 `cand` 的每个置位 k 写成 i + k，返回写出的个数。它的前置条件是 `dst` 至少有 popcount 个空位，所以先把 `out` 扩到多出 64 项，写完后缩回实际个数。

m ≥ 3 时逐个取出候选：`countr_zero` 给出最低置位，`cand &= cand - 1` 清掉它，循环次数等于候选数。验证只比较中间 m − 2 个字节，读的范围是 `text[j+1..j+m-1)`，因为 j ≤ n − m，它在 text 之内。候选按位从低到高处理，块按起点递增处理，输出因此自然递增。`candidates` 和 `should_fallback` 属于 16.5 节的回退设计，这里先略过。

以 16.2 节的 `"aca"` 为例，若文本足够长、这 9 个字节位于某块开头，`cand` 的低 9 位是 `0b000101000`，即 bit 3 与 bit 5。第一轮 `countr_zero` 得 3，`memcmp` 比较 `text[4]` 与 `'c'` 成功。第二轮得 5，比较 `text[6] = 'd'` 失败。

## 16.4 NEON：每块 16 个起点

NEON 版本的预筛选部分与 AVX-512 一一对应，差别在于比较结果是 0x00 / 0xFF 向量。`vdupq_n_u8` 把模式字节复制到 16 个 lane，`vld1q_u8` 读 16 字节，`vceqq_u8` 在相等的 lane 写 0xFF、不等的 lane 写 0x00。我们用 `vandq_u8` 按位合并两个比较，再用第 2 章的 `nibble_mask` 转成位图。

```cpp file=neon.cpp
  // 与 AVX-512 版相同的块条件，块宽 16：i + b + 16 <= n。
  for (; starts - i >= 16; i += 16) {
    const uint8x16_t eq =
        vandq_u8(vceqq_u8(vld1q_u8(t + i), first), vceqq_u8(vld1q_u8(t + i + b), last));
    // nibble_mask 给每个 lane 4 个相同的位。只留每个 nibble 的最低位，
    // 之后每轮清一位恰好对应一个 lane，lane 号是位下标除以 4。
    std::uint64_t cand = ch02::nibble_mask(eq) & 0x1111111111111111;
    if (m > 2) {
      candidates += static_cast<std::size_t>(std::popcount(cand));
    }
    while (cand != 0) {
      const std::size_t j = i + static_cast<std::size_t>(std::countr_zero(cand)) / 4;
      // m <= 2 时两个位置覆盖了整个模式，候选就是匹配。
      if (m <= 2 || std::memcmp(t + j + 1, pattern.data() + 1, m - 2) == 0) {
        out.push_back(j);
      }
      cand &= cand - 1;
    }
    if (should_fallback(candidates, m, i + 16)) {
      shift_and_into(text.subspan(i + 16), pattern, i + 16, out);
      return out;
    }
  }
```

函数开头的特判与 AVX-512 版相同，未列出。`nibble_mask` 让 lane k 占 bit 4k..4k+3，四位相同。第 2 章 2.6 节说明了这种表示不能直接用 `m &= m - 1` 遍历：同一个 lane 会被报告 4 次。我们采用那里的方案 (i)，先与 `0x1111111111111111` 相与，每个 nibble 只留最低位。

例如 lane 3 与 lane 5 是候选，其余 lane 不是。下表只列 lane 0..7（lane 8..15 全为 0），lane 从高到低排列，与十六进制的书写顺序一致：

| lane | 7 | 6 | 5 | 4 | 3 | 2 | 1 | 0 |
|---|---|---|---|---|---|---|---|---|
| `eq` 的字节 | 00 | 00 | FF | 00 | FF | 00 | 00 | 00 |
| `nibble_mask` 的 nibble | 0 | 0 | F | 0 | F | 0 | 0 | 0 |
| 与 `0x1111...` 之后 | 0 | 0 | 1 | 0 | 1 | 0 | 0 | 0 |

第二行连起来是 `0x00F0F000`，第三行是 `0x00101000`。第一轮 `countr_zero` 得 12，除以 4 是 lane 3。第二轮得 20，即 lane 5。这里我们不调用 `emit_positions`，因为相与之后 lane k 位于 bit 4k，`emit_positions` 会给出 i + 4k。m ≤ 2 的情形并入同一个循环，用 `m <= 2 ||` 跳过验证。

| | AVX-512BW | NEON |
|---|---|---|
| 每块起点数 | 64 | 16 |
| 比较结果 | 两个 `__mmask64` | 两个 0x00 / 0xFF 向量 |
| 合并 | 整数 `&` | `vandq_u8` |
| 转成位图 | 不需要 | `nibble_mask` 后与 `0x1111...` 相与 |
| 候选下标 | `countr_zero(cand)` | `countr_zero(cand) / 4` |

除块宽外，两种 ISA 的差别来自比较结果的形式，NEON 因此多出后两行的位图转换与下标换算。验证、回退和尾部的代码相同。NEON 实现已在 qemu 下验证正确性，本章不给出 NEON 的性能结论。

## 16.5 偏移选择、对抗输入与回退

本节回答两个问题：两个偏移选在哪里，以及候选太多时怎么办。预筛选的耗时由向量扫描和验证两部分组成，候选密度决定后者。

我们用测试 `Ch16.CandidateDensity` 统计每 KB 文本的候选数。文本有两种：(i) 长度 2^16 的类英文文本，由 `english_like_text` 从 64 个常用词中随机取词生成，(ii) 同样长度的全 `'a'` 文本。普通输入的模式取自类英文文本的第 1000 个字节起，对抗输入的模式是全 `'a'`。

| 输入 | m | 模式 | 候选 / KB | 匹配 / KB |
|---|---|---|---|---|
| 类英文 | 4 | `"and "` | 15.03 | 2.58 |
| 类英文 | 16 | `"and from on had "` | 10.97 | 0.02 |
| 全 `'a'` | 4 | `"aaaa"` | 1023.95 | 1023.95 |
| 全 `'a'` | 16 | 16 个 `'a'` | 1023.77 | 1023.77 |

在类英文文本上，1024 个起点中只有约 11 到 15 个进入验证。全 `'a'` 文本上每个合法起点都是候选，预筛选不起作用。

两个类英文模式的首尾字节都是 `'a'` 和空格，在这份文本中频率分别为 54.0‰ 与 198.5‰。若两个位置独立，候选数应为 1024 × 0.0540 × 0.1985 ≈ 11.0 每 KB。m = 16 时实测 10.97，与独立假设相符。m = 4 时两个位置只相距 3 个字节，实测 15.03，比独立假设多约 37%。相邻字节受词的拼写约束，频率相乘的估计在近距离上会失准。

选择罕见字节作为 a、b 通常能减少候选。练习 `rare_byte_offsets` 按一张英文字节频率表选出模式中频率最低的两个位置。在同一份文本上，`"the market"` 选出 `'m'` 与 `'k'`（偏移 4、7），候选数从首尾偏移的 338 降到 196。`"and from on had "` 选出 `'f'` 与 `'m'`，从 702 降到 217。`"there is"` 却从 237 升到 399：它选出的 `'h'` 与 `'r'` 相距 2，在 `"there"` 与 `"her"` 中总是一起出现。频率表只描述单个字节，偏移的效果最终要在目标语料上测量。

对抗输入是另一类问题。全 `'a'` 文本中每个起点都是候选，每次验证比较 m − 2 个字节，总工作量接近 nm，与朴素算法同阶。换偏移也没有帮助，因为模式的每个字节都是 `'a'`。完整的设计需要在候选过密时回退到一个有线性最坏界的算法。我们的阈值如下：

```cpp file=kernels.hpp
// 候选密度阈值。每个候选的验证代价折算为 m + 16 字节：m 是 memcmp 至多比较的字节数，
// 16 是我们为一次调用与一次分支的固定开销选的折算值。预筛选扫描了 scanned 个起点之后，
// 若累计代价超过 4 * scanned + 4096，剩余文本改用 Shift-And。m > 64 时没有回退。
inline bool should_fallback(std::size_t candidates, std::size_t m, std::size_t scanned) {
  return m <= 64 && candidates * (m + 16) > 4 * scanned + 4096;
}
```

原生实现每处理完一块调用一次 `should_fallback`，条件成立时从下一块的第一个起点开始改用 16.6 节的 Shift-And，直到文本结束。这条规则给出一个界。在触发前的最后一次检查中，累计代价不超过 4 × scanned + 4096，再加上触发的那一块，验证读的字节数不超过 4n + 4096 + Wm。回退之后 Shift-And 每个字节做常数次运算。所以对 3 ≤ m ≤ 64，总工作量是 O(n)。m ≤ 2 时不需要验证，不计候选。

规则中的三个常数各有作用。系数 4 是验证的预算，平均每扫描一个起点，验证可以花 4 个字节的代价，超出预算说明预筛选已经不划算。4096 的余量防止文本开头一小段密集候选就触发回退。

每个候选额外计 16 字节，是因为只按 m 字节计代价时短模式永远不回退。每个起点至多一个候选，所以 m = 4 时 4 × candidates 不超过 4 × scanned，阈值不会触发。按这种计法，`find_all_avx512` 在全 `'a'`、m = 4 的输入上耗时约 208 µs，是下表中 Shift-And 的 2.5 倍，时间花在每个候选一次的 `memcmp` 调用和分支上。

按这条规则手算全 `'a'` 输入上的触发点。AVX-512 每块 64 个候选。m = 16 时 k 块后的代价是 64k × 32 = 2048k，阈值是 256k + 4096，k = 3 时 6144 > 4864 首次成立。m = 4 时代价 1280k，k = 5 时 6400 > 5376 首次成立（k = 4 时两边都是 5120）。在类英文文本上，m = 4 的代价约为每 KB 15 × 20 = 300，远低于每 KB 4096 的阈值，回退不会发生。

m > 64 时本章没有回退，预筛选在对抗输入上的最坏工作量仍接近 nm。完整的实现需要一个支持任意 m、最坏 O(n) 的算法作为后备，例如 KMP 或 Two-Way 算法。本章没有实现它，这部分设计留作未解决的问题。

`bench.cpp` 在两种输入、两种 m 上比较三种算法。下表是 CPU 时间，单位 µs，文本长度 2^16。测量条件：Intel Xeon Gold 5418Y（Sapphire Rapids），GCC 14.2，Release 构建，Google Benchmark 每项重复 10 次取中位数，用 `taskset` 固定在一个核上。测量时机器上有其他任务运行（load average 约 7），绝对值可能偏大，比例更可靠。

| 输入 | m | 朴素参考 | AVX-512 预筛选 | Shift-And |
|---|---|---|---|---|
| 类英文 | 4 | 87.9 | 5.96 | 49.2 |
| 类英文 | 16 | 86.5 | 4.84 | 47.1 |
| 全 `'a'` | 4 | 344 | 83.4 | 83.5 |
| 全 `'a'` | 16 | 509 | 83.0 | 83.7 |

在类英文文本上，预筛选比朴素参考快约 15 到 18 倍，比 Shift-And 快约 8 到 10 倍。在全 `'a'` 上，预筛选在前几块后回退，耗时与 Shift-And 相同。这两行中 Shift-And 比类英文行慢约 70% 到 80%，因为每个起点都要追加一个输出。朴素参考在全 `'a'` 上随 m 变慢，这是它 O(nm) 的最坏行为。

## 16.6 位并行 Shift-And

Shift-And 把"哪些模式前缀正在匹配"压进一个机器字。本节给出它的定义、一个手算例子和实现。它是经典的位并行（bit-parallel）算法，我们用它作为 16.5 节的回退。

设 m ≤ 64。对每个字节值 c 预先算出位图 M[c]，bit j 为 1 当且仅当 `p[j] == c`。读到第 k 个字节之后，状态 D 的 bit j 为 1 当且仅当 `text[k-j..k] == p[0..j]`（这里两个区间都包含两端，与契约中的半开区间不同），即以位置 k 结尾的后缀匹配模式的前 j + 1 个字节。读入下一个字节 c 时，更新如下（伪代码）：

```
D = ((D << 1) | 1) & M[c]      // 伪代码，与下方源码中的更新相同
```

新的 bit j 为 1 需要两个条件：`p[j] == c`，以及前 j 个字节在上一步已经匹配。左移把上一步的 bit j−1 移到 bit j，表示把长度为 j 的部分匹配延长一个字节。OR 1 设置 bit 0，表示长度为 0 的前缀总是匹配，于是从当前字节开始的新匹配也被考虑。最后与 M[c] 相与，排除新字节不符的那些长度。D 的 bit m−1 为 1 时，模式完整匹配，起点是 k − m + 1。

以 p = `"aba"`、text = `"ababa"` 为例。M[`a`] = `0b101`（bit 0 与 bit 2），M[`b`] = `0b010`，其余为 0。D 从 0 开始：

| k | 字节 | `(D << 1) \| 1` | `& M[c]` | bit 2 |
|---|---|---|---|---|
| 0 | a | `0b0001` | `0b001` | 0 |
| 1 | b | `0b0011` | `0b010` | 0 |
| 2 | a | `0b0101` | `0b101` | 1，起点 0 |
| 3 | b | `0b1011` | `0b010` | 0 |
| 4 | a | `0b0101` | `0b101` | 1，起点 2 |

k = 2 时 `0b101` 同时记录了两件事：bit 2 表示 `"aba"` 已完整匹配，bit 0 表示最后一个 `a` 可能是下一次匹配的开头。k = 4 的第二次匹配正是从这个 bit 0 延长而来，所以重叠匹配不需要特殊处理。k = 3 时左移产生的 bit 3 超出模式长度，与 M[`b`] 相与后被清掉。测试 `Ch16.ShiftAndTrace` 逐步检查这张表。

若去掉 OR 1，D 从 0 出发，左移与相与都保持 0，任何匹配都无法开始。

```cpp file=scalar.cpp
  // M[c] 的 bit j 为 1 当且仅当 p[j] == c。
  std::array<std::uint64_t, 256> M{};
  for (std::size_t j = 0; j < m; ++j) {
    M[pattern[j]] |= std::uint64_t{1} << j;
  }
  const std::uint64_t full = std::uint64_t{1} << (m - 1);
  // D 的 bit j 为 1 当且仅当 text[k-j..k] == p[0..j]，即以 k 结尾的后缀匹配模式前 j+1 个字节。
  std::uint64_t D = 0;
  for (std::size_t k = 0; k < n; ++k) {
    D = ((D << 1) | 1) & M[text[k]];
    if (D & full) {
      out.push_back(base + k + 1 - m);
    }
  }
```

这段代码位于 `shift_and_into` 中，前面已处理 m = 0 与 m > n。M 是 256 项、每项 8 字节的表，构建它需要 m 次或运算。m = 64 时 `full` 是 bit 63，左移把 bit 63 移出字的范围，这正是"长度超过 64 的部分匹配不存在"。

Shift-And 每个文本字节只做一次查表、一次移位、一次或、一次与，工作量与模式内容无关，所以对抗输入不会让它变慢。它的限制在依赖链上：下一个 D 依赖上一个 D，循环携带依赖使它每个字节至少要等一次移位、或、与的延迟。16.5 节的耗时表中，它在类英文文本上的吞吐量约为每秒 1.3 GB，低于预筛选。预筛选一次比较 64 个起点，Shift-And 一次处理一个文本字节，但一个字并行表示了 m 个部分匹配状态。

这是 SIMD 的另一个维度。把多个模式或多个独立的输入流各放进一个向量 lane，每个 lane 运行一份 Shift-And，可以在依赖链长度不变的情况下增加吞吐量。这与预筛选一次检查许多文本位置是不同的并行方式。练习 `multi_pattern` 中要先决定 lane 对应的是候选位置还是模式。

## 16.7 正则表达式：分解与状态组织

本节只用文字说明。正则匹配一般不能直接套用两位置预筛选，因为模式不再是固定字节串。生产级的引擎通常把正则分解为三部分：(i) 字面量片段，例如 `error: [0-9]+ bytes` 中的 `error: ` 与 ` bytes`，(ii) 围绕字面量命中的局部验证，(iii) 处理剩余结构的较小自动机。字面量检测可以用本章的预筛选完成，它让引擎跳过大量不可能匹配的区域，只在命中附近启动自动机。

自动机部分难以按文本位置并行。DFA 的下一个状态由当前状态和当前字节决定，相邻字节的转移不能独立执行，这与 16.6 节 Shift-And 的循环携带依赖是同一种约束。可用的并行维度包括：用位集表示 NFA 的多个活跃状态（Shift-And 是它在单个字面量上的特例），同时运行多个输入流，以及调整状态编码与转移表布局，使每步转移的延迟更短。Hyperscan 是这类分解的一个完整实现，延伸阅读给出了它的论文。某种正则子集上有效的技巧，不能推广到任意正则语义，例如反向引用就超出了有限自动机的表达能力。

## 测试

`test.cpp` 把每个实现与朴素参考对照，m ≤ 64 时也对照 Shift-And。模式长度取 0、1、2、3、4、16、63、64、65，覆盖空模式、不需要验证的 m ≤ 2、需要验证的最短 m = 3，以及 Shift-And 的上界 64 前后。测试输入有五类：

- `EnglishText`：5000 字节类英文文本，模式取自文本本身或常见片段，另有一个不出现的 `"zzz"`。
- `BinaryAlphabet`：字母表 {a, b} 上的随机文本。每个字节以 1/2 概率命中，候选约占起点的 1/4，验证路径被反复执行。
- `AllSameByte`：全 `'a'` 文本找全 `'a'` 模式（n = 3000 时 3 ≤ m ≤ 64 都触发回退），找中间带一个 `'b'` 的模式（全部是候选、没有匹配），以及类英文与全 `'a'` 拼接的文本，检查回退之后的匹配仍被找到。周期为 2 的 `"abab..."` 检查大量重叠匹配。
- `BlockBoundaries`：匹配放在 14..17、62..66、127..129 等块边界前后，以及最后一个合法起点 n − m。
- `GuardPage`：text 贴着不可访问页，n 取 0..140，模式取 text 的最后 m 个字节，使匹配恰好结束在页边界上。整块 load 若越过第 n 个字节，进程会收到 SIGSEGV。

`Examples` 检查契约中的小例子和 16.2 节 `"abracadabra"` 的候选数，`ShiftAndTrace` 检查 16.6 节的表，`CandidateDensity` 检查 16.5 节第一张表的计数并打印每 KB 的值，`FallbackThreshold` 检查 16.5 节手算的回退触发点。

```sh
./build/release/labs/16_matching/ch16_test --gtest_filter='Ch16.*'
```

## 练习

#### 练习 `multi_pattern`（推荐）

在 `exercises.cpp` 中实现两个函数，契约见 `kernels.hpp`：在 text 中查找至多 4 个、长度 1..16 的固定串，输出所有 `(offset, pattern)`，按 offset、再按模式下标排序。

先写 `multi_find_scalar`：逐个模式调用 `find_all_scalar`，合并后排序。它是参考版本。再写 `multi_find_native`：每块只 load 一次 `text[i..i+W)`，与每个模式 k 的首字节比较。对每个模式 k 另 load `text[i+m_k−1..i+m_k−1+W)`，与它的末字节比较。两个结果相与，得到模式 k 的候选位图。把各模式位图的或作为外层循环，对每个候选位置按 k 递增检查各模式，输出就自然满足排序要求。

整块条件要按最长的模式计算，剩余部分可以对 `text.subspan(i)` 调用 `multi_find_scalar`，再给 offset 加上 i。完成后 `Ch16Exercise.MultiPattern` 会从 skipped 变为实际检查，它包括互相重叠的模式（`"a"`、`"aa"`、`"aaaa"`、16 个 `'a'`）和保护页。

写完后回答：你的实现中，向量 lane 对应的是候选位置还是模式。若改为每个 lane 对应一个模式、每个 lane 运行一份 Shift-And，每步需要哪些向量运算。

#### 练习 `rare_byte_offsets`（实践）

实现 `rare_byte_offsets`：按 `english_frequency` 选出模式中频率最低的两个位置，频率相同时取较小的下标，返回 a < b。m = 1 时返回 (0, 0)。`english_frequency` 只列出空格与小写字母，大写字母、标点等字节的频率是 0，会最先被选中。例如 `"the quick"` 中 `'q'` 的频率是 1‰，`'k'` 是 6‰，结果是 (4, 8)。测试 `Ch16Exercise.RareByteOffsets` 检查几个小例子，以及 16.5 节给出的三个模式的偏移与候选数。

然后自选几个模式，用 `prefilter_candidates` 在 `english_like_text(1 << 16)` 上比较罕见字节偏移与首尾偏移的候选数，找一个罕见字节偏移更差的例子，并解释原因。

#### 练习 `false_negative`（思考）

预筛选允许假阳性。说明为什么它不能允许假阴性（false negative）。再判断下面的改动是否保持正确：把候选条件改为 `text[i] == p[0]` 或 `text[i+m-1] == p[m-1]`（把两个比较的与换成或）。

#### 练习 `or_one`（思考）

Shift-And 更新式中的 OR 1 起什么作用。用 16.6 节的 `"aba"` 与 `"ababa"` 说明：若把 OR 1 改为只在 k = 0 时执行一次，结果会少掉哪个匹配。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 广播模式字节 | `_mm512_set1_epi8` | `vdupq_n_u8` |
| 非对齐读 | `_mm512_loadu_si512` | `vld1q_u8` |
| 字节相等比较 | `_mm512_cmpeq_epi8_mask`（结果为 mask） | `vceqq_u8`（结果为向量） |
| 合并两个条件 | `__mmask64` 上的 `&` | `vandq_u8` |
| 转成位图 | 不需要 | `ch02::nibble_mask`（第 2 章） |
| 遍历候选 | `std::countr_zero`、`cand &= cand - 1`，或 `ch02::emit_positions` | 与 `0x1111...` 相与后同左，下标除以 4 |
| 候选计数 | `std::popcount` | `std::popcount` |

## 延伸阅读

- Wojciech Muła. [SIMD-friendly algorithms for substring searching](http://0x80.pl/articles/simd-strfind.html)：两位置预筛选的详细介绍与多种 ISA 上的变体。读它的 generic SIMD 一节，与本章的首尾字节版本对照。
- Ricardo Baeza-Yates, Gaston H. Gonnet. A New Approach to Text Searching. Communications of the ACM 35(10), 1992：Shift-And / Shift-Or 的原始论文。读它如何把同一框架扩展到字符类与带错误的匹配。
- Maxime Crochemore, Dominique Perrin. Two-Way String-Matching. Journal of the ACM 38(3), 1991：线性最坏时间、常数额外空间的子串算法，可作为 16.5 节中 m > 64 时缺少的回退。
- Xiang Wang et al. [Hyperscan: A Fast Multi-pattern Regex Matcher for Modern CPUs](https://www.usenix.org/conference/nsdi19/presentation/wang-xiang). NSDI 2019：读它如何把正则图分解为字面量与较小的自动机，以及各部分分别在哪个维度上并行。
- [memchr](https://github.com/BurntSushi/memchr)（Rust）：`memmem` 的预筛选用一张字节频率排名表选择罕见字节，对应练习 `rare_byte_offsets`。读它的频率表从哪里来，以及预筛选失效时如何关闭。
