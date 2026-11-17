# 第 2 章 · 比较、mask 与位置提取

一次向量比较给出一组逐 lane 的布尔值。后续代码要用这组布尔值回答的问题有三种："块中有没有匹配""第一个匹配在哪里""所有匹配在哪里"。三个问题需要的信息量不同，适合的表示和提取方式也不同。本章实现在一段字节中查找最多 4 个候选字节（needle）的 `find_first_of`，并推导两种 ISA 下从比较结果到位置的转换。

AVX-512 的比较直接产生每 lane 一位的位图（bitmap），NEON 的比较产生每 lane 一字节的 0x00 / 0xFF 向量。本章给出的 `emit_positions`、`nibble_mask`、`movemask16` 与 `movemask64` 被后续章节（例如第 4、11、12、16、17 章）直接复用，所以这里把每个函数的位级推导写完整。

先修：第 1 章（元素语义、整数范围与转换）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、`emit_positions`、各实现的声明和 `*_impls()` 列表 |
| `neon_mask.hpp` | NEON 比较向量到标量位图的三种转换，供后续章节包含 |
| `scalar.cpp` | 标量参考实现 |
| `x86.cpp` | AVX-512BW 实现，以及只用于基准的 `find_first_of_avx512_probe` |
| `neon.cpp` | NEON 实现 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 差分测试、穷举测试与保护页测试 |
| `bench.cpp` | 不同首个命中位置下的 `find_first_of` 基准 |

```sh
cmake --build --preset release && ./build/release/labs/02_masks/ch02_test
./build/release/labs/02_masks/ch02_bench
```

## 2.1 三个问题，三种信息量

设输入块为 `x[0..63]`，`eq[i]` 表示 `x[i]` 等于某个候选字节。三个问题对 `eq` 的要求依次增加。存在性只要求把 64 个布尔值归约（reduction）成 1 位。首个位置要求保留位置顺序，结果是 0..63 中的一个下标或"没有"，共 65 种可能。全部位置要求保留整个集合，它可以写成 64 位的位图，也可以写成下标列表，列表长度等于匹配数。

具体例子：若块中位置 3、17、40 匹配，位图是 `2^3 + 2^17 + 2^40 = 0x0000010000020008`。存在性的答案是"有"，首个位置是 3，全部位置是 `{3, 17, 40}`。写成 `std::size_t` 列表要 24 字节，位图只要 8 字节。

这个差别决定了代码的结构。如果调用者只关心首个位置，把每个块都转换为完整下标列表就做了多余的工作。更常见的做法是先用便宜的归约判断块中有没有匹配，只在少数命中的块上做提取。本章的 NEON 实现按这个顺序写。2.7 节说明 AVX-512 上编译器已经按这个顺序生成代码，并测量把存在性测试放宽到每 4 块一次的效果。

## 2.2 从位图提取位置

对于 64 位位图，最低的置位对应最早的匹配。本节的 `emit_positions` 按递增顺序写出全部置位位置，后续章节在 AVX-512 代码中直接复用它。

```cpp file=kernels.hpp
// 把紧凑位图 m 中每个置位的下标加上 base，按递增顺序写到 out，返回写出的个数。
// 要求 out 至少能容纳 popcount(m) 项。循环次数等于 popcount(m)，与 64 无关。
inline std::size_t emit_positions(std::uint64_t m, std::size_t base, std::size_t *out) {
  std::size_t k = 0;
  while (m != 0) {
    // 循环条件保证 m != 0，countr_zero 的结果因此落在 0..63。
    out[k++] = base + static_cast<std::size_t>(std::countr_zero(m));
    m &= m - 1; // 清掉最低的置位
  }
  return k;
}
```

每一轮先用 `std::countr_zero` 求最低置位的下标，写出 `base` 加该下标，再用 `m &= m - 1` 清掉这一位。`base` 是本块在整个输入中的起始偏移，调用者逐块调用时传入 `i`。

`m & (m - 1)` 的推导如下。把 `m` 写成二进制 `u 1 0...0`，其中 `u` 是高位部分，最低置位后面跟着 t 个 0。减 1 时借位穿过这 t 个 0，结果是 `u 0 1...1`。两者相与，`u` 不变，最低置位和它后面的 t 位都变成 0。所以这个运算恰好清掉最低置位，其余位不变。

以 `m = 0x28 = 0b101000` 为例。第一轮 `countr_zero` 得 3，`m - 1 = 0b100111`，相与得 `0b100000`。第二轮 `countr_zero` 得 5，`m - 1 = 0b011111`，相与得 0，循环结束。输出是 `{3, 5}`，循环执行 2 轮，等于 `popcount(0x28)`。循环次数只取决于匹配数，稀疏的位图只需几轮。测试 `Ch02.EmitPositions` 检查了这个例子。

循环条件 `m != 0` 还让代码不依赖 0 的 trailing zero 计数。C++20 的 `std::countr_zero(0)` 对 64 位整数返回 64，GCC 和 Clang 的 `__builtin_ctzll(0)` 却是未定义行为，x86 的 `bsf` 在源操作数为 0 时也不定义结果。我们在 `while` 条件里排除 0，这样把 `countr_zero` 换成其中任何一种写法，`emit_positions` 都正确。

## 2.3 契约与标量参考

`find_first_of` 从最多 4 个 needle 中找首个命中。下面是 `kernels.hpp` 中的契约。

```cpp file=kernels.hpp
// 在 input 中找第一个等于 needles 中某个字节的位置，找不到时返回 input.size()。
// 前置条件：needles.size() <= 4。多于 4 个时原生实现只看前 4 个，属于契约之外。
// needles 为空时返回 input.size()。input 为空时不读 input 的任何字节。
using FindFirstFn = std::size_t(Bytes input, Bytes needles);
```

契约有三个边界情形。(i) 找不到时返回 `input.size()`，与标准库 `find` 系列返回尾后位置的习惯一致，调用者用一次比较即可判断。(ii) `needles` 为空时没有任何字节能命中，返回 `input.size()`。(iii) `input` 为空时不得读内存，因为空 span 的指针可能指向不可访问的页，保护页测试会检查这一点。

上限 4 是一个设计选择。每多一个 needle，原生实现就多一次比较和一次 OR，4 个比较在两种 ISA 上都只占很少的寄存器。更大的字节集合适合用第 4 章的查表分类，那里的成本与集合大小无关。

```cpp file=scalar.cpp
std::size_t find_first_of_scalar(Bytes input, Bytes needles) {
  for (std::size_t i = 0; i < input.size(); ++i) {
    for (const std::uint8_t c : needles) {
      if (input[i] == c) {
        return i;
      }
    }
  }
  return input.size();
}
```

标量参考逐字节检查每个 needle，第一次相等时返回。空 `input` 不进入外层循环，空 `needles` 不进入内层循环，两种情形都落到最后的 `return input.size()`。

## 2.4 AVX-512：比较、合并、取最低位

原生实现总是做 4 次比较，不随 `needles.size()` 分支。needle 不足 4 个时，我们用最后一个补齐。

```cpp file=kernels.hpp
// 原生实现总是做 4 次比较。needles 不足 4 个时，用最后一个补齐到 4 个，
// 重复比较同一个字节不改变 OR 的结果。要求 needles 非空。
inline std::uint8_t padded_needle(Bytes needles, std::size_t j) {
  return needles[std::min(j, needles.size() - 1)];
}
```

例如 `needles = {',', ';'}` 时 `needles.size() - 1 = 1`，`j = 0, 1, 2, 3` 分别取下标 `min(j, 1) = 0, 1, 1, 1`，补齐为 `{',', ';', ';', ';'}`。补齐有两种被拒绝的替代方案。在循环内按 needle 个数分支，每块都要多付一次分支。用一个"不会出现"的字节补齐也不可行，因为输入可以包含全部 256 个字节值。重复一个已有 needle 没有这些问题，它与 x 的比较结果和原 needle 相同，OR 进去不改变结果。`needles.size() - 1` 在 `needles` 为空时会下溢，所以各原生实现先单独处理空集合。

```cpp file=x86.cpp
// x 中等于 c[0..3] 任一字节的 lane 在结果中置 1。
__attribute__((target("avx512f,avx512bw"))) inline __mmask64 match4(__m512i x, const __m512i *c) {
  const __mmask64 k01 =
      _kor_mask64(_mm512_cmpeq_epi8_mask(x, c[0]), _mm512_cmpeq_epi8_mask(x, c[1]));
  const __mmask64 k23 =
      _kor_mask64(_mm512_cmpeq_epi8_mask(x, c[2]), _mm512_cmpeq_epi8_mask(x, c[3]));
  return _kor_mask64(k01, k23);
}
```

参数 `c` 指向 4 个广播向量。`find_first_of_avx512` 在主循环之前用 `_mm512_set1_epi8(padded_needle(needles, j))` 把第 j 个 needle 复制到全部 64 个 lane，得到 `c[j]`。`_mm512_cmpeq_epi8_mask` 比较 64 个字节，相等的 lane 在 `__mmask64` 中置 1，bit i 对应字节 i。`_kor_mask64` 在 mask 寄存器之间做按位或，对应指令 `korq`。四个 mask 两两合并，两次 OR 互不依赖，第三次 OR 等两者完成。带 mask 的比较 `_mm512_mask_cmpeq_epi8_mask(k, a, b)` 会把结果与 `k` 相与（结果写进 mask 寄存器的比较只有这种置零形式，没有 merge-masking），它适合表达"同时满足"，不能代替这里的 OR。

```cpp file=x86.cpp
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    const std::uint64_t m = _cvtmask64_u64(match4(_mm512_loadu_si512(input.data() + i), c));
    if (m != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(m));
    }
  }
  return i + find_first_of_scalar(input.subspan(i), needles);
```

主循环每次处理 64 字节。`_cvtmask64_u64` 把 mask 转成通用寄存器中的整数，非零时最低置位就是块内首个命中，加上 `i` 得到全局位置。剩下不足 64 字节的尾部交给标量参考，它返回相对 `input.subspan(i)` 的位置，加上 `i` 后在不命中时恰好等于 `n`。`n - i >= 64` 的写法不会对 `i + 64` 做可能溢出的加法，`n < 64` 时循环一次也不执行，不发生整块 load。

例如 `needles = {',', ';'}`，补齐后 `c = {',', ';', ';', ';'}`。输入长 64 字节，前 5 个字节是 `"ab;c,"`，其余字节都不是 needle。四次比较的 mask 低 5 位依次是 `0b10000`（与 `','` 比较，位置 4 相等）和三个 `0b00100`（与 `';'` 比较，位置 2 相等）。合并后的 mask 低位是 `0b10100 = 0x14`，`countr_zero` 得 2，函数返回 2。测试 `Ch02.FindFirstOfTextExample` 检查这个例子。

## 2.5 NEON：从 0x00 / 0xFF 向量得到位置

NEON 没有 mask 寄存器。`vceqq_u8` 的结果是 16 个字节，相等的 lane 为 0xFF，其余为 0x00，可以直接参与 `vorrq_u8` 等逻辑运算。问题出在最后一步。要得到位置，必须把 16 个字节的布尔值搬到一个通用寄存器中的整数里。AArch64 没有与 x86 `pmovmskb` 对应的单条指令，`neon_mask.hpp` 提供三种转换。它们都要求输入的每个字节全 0 或全 1，并以小端为前提。

### nibble_mask：每个 lane 占 4 位

```cpp file=neon_mask.hpp
inline std::uint64_t nibble_mask(uint8x16_t eq) {
  const uint8x8_t narrowed = vshrn_n_u16(vreinterpretq_u16_u8(eq), 4);
  return vget_lane_u64(vreinterpret_u64_u8(narrowed), 0);
}
```

`vreinterpretq_u16_u8` 把 16 个字节看作 8 个 16 位 lane，小端下 16 位 lane j 的低字节是 `eq[2j]`，高字节是 `eq[2j+1]`。`vshrn_n_u16(v, 4)` 把每个 16 位 lane 右移 4 位，再收窄（narrow）为低 8 位，所以结果字节 j 是原 16 位值的 bit 4..11。下表列出一个 16 位 lane 的四个 nibble 的去向。

| 原 16 位值的位 | 15..12 | 11..8 | 7..4 | 3..0 |
|---|---|---|---|---|
| 来源 | `eq[2j+1]` 的高 nibble | `eq[2j+1]` 的低 nibble | `eq[2j]` 的高 nibble | `eq[2j]` 的低 nibble |
| `vshrn_n_u16(·, 4)` 之后 | 丢弃 | 结果字节 j 的 bit 7..4 | 结果字节 j 的 bit 3..0 | 移出 |

从表中可以看出，结果字节 j 的低 nibble 来自 lane 2j，高 nibble 来自 lane 2j+1。因为每个比较字节全 0 或全 1，这两个 nibble 分别等于 lane 2j 与 lane 2j+1 的布尔值重复 4 次。最后把 8 个字节当作一个 64 位整数读出，小端下字节 j 落在 bit 8j..8j+7，于是 lane i 落在 bit 4i..4i+3。

例如只有 lane 1 和 lane 6 命中。16 位 lane 0 的值是 `0xFF00`（高字节是 lane 1），右移 4 位得 `0x0FF0`，收窄得 `0xF0`。16 位 lane 3 的值是 `0x00FF`（低字节是 lane 6），右移 4 位并收窄得 `0x0F`。读出的整数是 `0x0F0000F0`，`countr_zero` 得 4，除以 4 得 lane 1。

这种每个 lane 重复 4 位的表示称为重复位 mask（repeated-bit mask）。它只用一次 `vshrn` 和一次取 lane。全零时 `countr_zero` 得 64，除以 4 恰好是 16，即块中的 lane 数。小端前提来自两处映射：reinterpret 后 16 位 lane 的字节顺序，以及 64 位整数中字节的顺序。Linux、macOS 与 Windows 上的 AArch64 都按小端运行。本章没有在大端 AArch64 上测试，在那里这两处映射要重新验证。

### movemask16 与 movemask64：紧凑位图

后续章节有时需要与 AVX-512 相同的每 lane 一位的位图，例如要和其他位图做移位或按位运算时。`movemask16` 给每个 lane 分配一个 2 的幂作为权重，再横向（horizontal）相加。

```cpp file=neon_mask.hpp
inline std::uint16_t movemask16(uint8x16_t eq) {
  const uint8x16_t weights = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};
  const uint8x16_t t = vandq_u8(eq, weights);
  return static_cast<std::uint16_t>(vaddv_u8(vget_low_u8(t)) |
                                    (vaddv_u8(vget_high_u8(t)) << 8));
}
```

`vandq_u8(eq, weights)` 让命中的 lane 保留自己的权重，未命中的 lane 变成 0。每半 8 个 lane 的权重互不相同，两个只含不同位的数相加不产生进位，所以 `vaddv_u8` 求出的和等于这些权重的按位或，最大值 255 不会溢出一个字节。高半的和左移 8 位后与低半合并。例如 lane 0、3、9 命中：低半的和是 `1 + 8 = 9`，高半的和是 2，结果是 `9 | (2 << 8) = 0x209`，bit 0、3、9 置位。

`movemask64` 把四个向量合成 64 位位图，向量 k 的 lane i 对应 bit 16k+i。它用三层 `vpaddq_u8` 代替四次 `vaddv`。下面的片段从函数体中间开始，`weights` 与 `movemask16` 中的权重表相同，lane i 的权重是 `2^(i mod 8)`。

```cpp file=neon_mask.hpp
  uint8x16_t ab = vpaddq_u8(vandq_u8(a, weights), vandq_u8(b, weights));
  const uint8x16_t cd = vpaddq_u8(vandq_u8(c, weights), vandq_u8(d, weights));
  ab = vpaddq_u8(ab, cd);
  ab = vpaddq_u8(ab, ab);
  return vgetq_lane_u64(vreinterpretq_u64_u8(ab), 0);
```

`vpaddq_u8(p, q)` 把 `p` 的相邻两个字节相加，得到结果的字节 0..7，再对 `q` 做同样的事，得到字节 8..15。

下表按层列出结果字节汇集了哪些输入 lane。"lane 0..3" 表示该字节是这 4 个 lane 的权重之和。

| 层 | 结果字节 0..7 | 结果字节 8..15 |
|---|---|---|
| 第一层 `ab` | `a` 的 lane {0,1}、{2,3}、……、{14,15} | `b` 的 lane 按同样方式两两成对 |
| 第一层 `cd` | `c` 的 lane 两两成对 | `d` 的 lane 两两成对 |
| 第二层 | 字节 0..3：`a` 的 lane 0..3、4..7、8..11、12..15。字节 4..7：`b` 按同样方式分组 | 字节 8..11：`c`。字节 12..15：`d` |
| 第三层 | 字节 0、1：`a` 的 lane 0..7、8..15。字节 2、3：`b`。字节 4、5：`c`。字节 6、7：`d` | 与字节 0..7 相同 |

从表中可以看出，每一层把相邻两个字节相加，一个字节汇集的 lane 数翻倍，三层后每个字节恰好汇集 8 个 lane。以向量 `a` 为例，第二层后字节 0 的 bit 0..3 是 lane 0..3，字节 1 的 bit 4..7 是 lane 4..7。每一层相加的两个字节置位互不重叠，所以加法等于按位或。第三层的字节 8..15 是重复的结果，取低 64 位时被丢弃。例如向量 `c` 只有 lane 5 命中，它落在字节 4 的 bit 5，也就是 64 位结果的 bit 8 × 4 + 5 = 37 = 16 × 2 + 5。

### NEON 的 find_first_of

```cpp file=neon.cpp
  for (; n - i >= 16; i += 16) {
    const uint8x16_t x = vld1q_u8(input.data() + i);
    // 每个 lane 是 0xFF（命中任一 needle）或 0x00，OR 保持这一形式。
    const uint8x16_t eq = vorrq_u8(vorrq_u8(vceqq_u8(x, c0), vceqq_u8(x, c1)),
                                   vorrq_u8(vceqq_u8(x, c2), vceqq_u8(x, c3)));
    // 先检查存在：横向最大值为 0 说明 16 个 lane 都没有命中。
    if (vmaxvq_u8(eq) == 0) {
      continue;
    }
    // 再提取：lane i 占 nibble_mask 的 bit 4i..4i+3，最低置位除以 4 就是 lane 号。
    return i + static_cast<std::size_t>(std::countr_zero(nibble_mask(eq))) / 4;
  }
  return i + find_first_of_scalar(input.subspan(i), needles);
```

循环每次处理 16 字节，四次 `vceqq_u8` 的结果用 `vorrq_u8` 合并。`vmaxvq_u8` 求 16 个字节的最大值，结果为 0 当且仅当没有命中，这一步只回答存在性。命中的块才调用 `nibble_mask` 并取 `countr_zero / 4`。以上一小节的例子，lane 1 与 lane 6 命中时 `vmaxvq_u8` 得 0xFF，`nibble_mask` 得 `0x0F0000F0`，返回 `i + 1`。

我们在 NEON 上选 `nibble_mask` 而不用 `movemask16`，因为首个位置只需要最低置位，重复位不妨碍 `countr_zero`，而 `nibble_mask` 的指令更少。把 `vmaxvq_u8` 省掉、直接测试 `nibble_mask(eq) != 0` 也是正确的写法，它把检查与提取合并成同一组指令。两种写法在真实 AArch64 CPU 上的快慢，本章没有测量，qemu 的运行时间不能回答这个问题。

两种 ISA 的对照如下：

| | AVX-512BW | NEON |
|---|---|---|
| 每块 | 64 字节 | 16 字节 |
| 比较结果 | `__mmask64`，每 lane 1 位 | `uint8x16_t`，每 lane 8 位 |
| 合并 4 个结果 | `_kor_mask64` | `vorrq_u8` |
| 存在性 | mask 是否为 0 | `vmaxvq_u8` 是否为 0 |
| 首个位置 | `countr_zero(m)` | `countr_zero(nibble_mask(eq)) / 4` |

表中最后一行的除以 4 来自表示的变化，下一节说明它对遍历全部位置的影响。

## 2.6 遍历重复位 mask

`emit_positions` 不能直接用在 `nibble_mask` 的结果上。每个命中 lane 有 4 个置位，`m &= m - 1` 每轮只清一位，同一个 lane 会被报告 4 次。以 `0x0F0000F0` 为例，第一轮 `countr_zero` 得 4，清掉 bit 4 后得 `0x0F0000E0`，第二轮 `countr_zero` 得 5，除以 4 仍是 lane 1。

有两种修正。(i) 先与 `0x1111111111111111` 相与，每个 nibble 只留最低一位，之后的遍历与 `emit_positions` 相同，只是下标除以 4。`0x0F0000F0` 相与后是 `0x01000010`，两轮分别得到 bit 4 与 bit 24，即 lane 1 与 lane 6。(ii) 每轮一次清掉整个 nibble，设 `t = countr_zero(m)`，则 `m &= ~(std::uint64_t{0xF} << t)`。因为 t 总是 4 的倍数，移位后的 `0xF` 恰好覆盖最低命中 lane 的 4 位。常量必须是 64 位。写成 `0xF << t` 时 `0xF` 是 32 位 `int`，t 可达 60，移位量不小于 32 是未定义行为。

两种修正都正确，选择取决于后续代码。方案 (i) 的循环体与 `emit_positions` 一致。方案 (ii) 保留了 mask 的原始形式，适合循环中还要用到其他 lane 的完整 nibble 的场合。练习 `find_all_of` 中的 `positions_of` 要求实现其中一种。表示从每 lane 1 位变成每 lane 4 位之后，遍历算法也必须跟着改，这是本章选用重复位 mask 时要付出的代价。

## 2.7 先检查存在，再提取

在 AVX-512 上，"每块转换为整数再测试"与"先在 mask 寄存器上测试，命中后再转换"在机器码层面没有差别。本机 GCC 14.2 生成的 `find_first_of_avx512` 中，`if (m != 0)` 被编译成 `kortestq k0, k0`，`kmovq` 与 `tzcnt` 只出现在命中后的路径上。构建 release 预设后，可以用下面的命令查看。

```sh
objdump -dC --no-show-raw-insn build/release/labs/02_masks/CMakeFiles/ch02.dir/x86.cpp.o \
  | grep -E '>:$|kortest|kmovq|tzcnt'
```

输出中每个函数名后面列出它包含的这三类指令，`find_first_of_avx512` 下依次是一条 `kortestq`、一条 `kmovq` 和一条 `tzcnt`。所以本章要比较的策略差别在于测试的粒度：每 64 字节测试一次，还是每 256 字节测试一次。

`find_first_of_avx512_probe` 实现第二种策略，它只在基准中与 `find_first_of_avx512` 对比，`kernels.hpp` 的注释说明了这一点。

```cpp file=x86.cpp
  for (; n - i >= 256; i += 256) {
    const __mmask64 k0 = match4(_mm512_loadu_si512(p + i), c);
    const __mmask64 k1 = match4(_mm512_loadu_si512(p + i + 64), c);
    const __mmask64 k2 = match4(_mm512_loadu_si512(p + i + 128), c);
    const __mmask64 k3 = match4(_mm512_loadu_si512(p + i + 192), c);
    // 四块合并成一次存在性测试。kortest 直接在 mask 寄存器上设置标志位。
    if (_kortestz_mask64_u8(_kor_mask64(k0, k1), _kor_mask64(k2, k3))) {
      continue;
    }
```

每轮处理 4 块，四个 mask 合并后用 `_kortestz_mask64_u8` 测试，结果为 1 表示 256 字节中没有命中。命中时代码依次检查 `k0` 到 `k3`，第一个非零的 mask 给出位置。不足 256 字节的部分先按 `find_first_of_avx512` 的方式逐块处理，再交给标量尾部。这个策略用更多的提前工作换取更少的分支。命中出现在第一块时，它仍然要比较完 256 字节才能返回。

测量的结论是：命中出现在前 64 字节时 `avx512_probe` 更慢，扫描 65536 字节无命中时它的时间少约 7%。下表给出依据，单位为 ns。

测量条件：Intel Xeon Gold 5418Y（Sapphire Rapids），GCC 14.2，Release（`-O3`），Google Benchmark 每项重复 10 次取中位数，进程用 `taskset` 绑定在一个核上。测量时机器上有其他负载（load average 约 7，共 96 个逻辑 CPU），CPU 频率调节未关闭。

输入：背景字节取自 `'a'..'z'`，needle 为 `{',', ';', '\n', '"'}`，输入在每次迭代中重复使用，n = 4096 时位于 L1，n = 65536 时超过 48 KiB 的 L1 数据缓存。

| n | 首个命中 | scalar | avx512 | avx512_probe |
|---|---|---|---|---|
| 4096 | 0 | 1.81 | 4.24 | 7.70 |
| 4096 | 64 | 377 | 5.30 | 7.70 |
| 4096 | 不命中 | 23346 | 98.7 | 93.3 |
| 65536 | 0 | 1.80 | 4.24 | 7.74 |
| 65536 | 64 | 375 | 5.30 | 7.71 |
| 65536 | 4096 | 23128 | 94.4 | 98.7 |
| 65536 | 不命中 | 370433 | 1593 | 1476 |

从表中可以读出三点。(i) 命中位置为 0 或 64 时，`avx512_probe` 的时间固定在约 7.7 ns，是 `avx512` 的约 1.45 至 1.8 倍，多出的部分来自它在返回前总要比较完 4 块。(ii) 扫描 65536 字节不命中时，`avx512_probe` 的时间约为 `avx512` 的 93%。n = 4096 不命中时两者的差别在波动范围内，我们在四次运行中测得 `avx512` 为 93.0 至 100 ns。命中位置为 4096 时 `avx512_probe` 慢约 5%。(iii) 命中位置为 0 时标量参考最快，因为 4 次广播 needle 等固定开销在只读 1 个字节时占主导。

标量列只用来说明扫描长度的影响。标量参考为可读性而写，每个字节都循环检查 needle 集合，它与 SIMD 的比例不代表优化过的标量代码与 SIMD 的差距。是否值得用 `avx512_probe` 取决于调用者的输入分布。命中通常很早出现时用 `avx512`，长段无命中占多数时 `avx512_probe` 有少量收益。

## 测试

`test.cpp` 把每个实现与标量参考对照，标量参考又与测试中按定义写出的 `naive_positions` 对照。测试分四类。

(i) 位图转换。`Ch02.EmitPositions` 用 0、单个最低位、最高位、全 1 和 1000 个随机位图检查 `emit_positions`，并在输出数组末尾放一个哨兵，确认它恰好写出 `popcount(m)` 项。在 AArch64 上，`Ch02.NeonMasksExhaustive` 穷举 16 个 lane 的全部 65536 种布尔向量，检查 `movemask16`、`nibble_mask` 与 `countr_zero / 4` 的结果。`Ch02.NeonMovemask64` 用全 0、全 1、64 个单 bit 及其补集和 1000 个随机位图检查 `movemask64`。

(ii) 字节值与位置。`FindFirstOfTextExample` 检查 2.4 节的手算例子。`FindFirstOfAllByteValues` 让 256 个字节值逐个作为 needle，在 0..255 正序和逆序排列的输入中查找，每个值的首个位置已知。`FindFirstOfLengthsAndPositions` 对长度 0..129 和 1 至 4 个 needle 的集合，在每个位置单独放一个命中，并在末尾再放一个，确认返回的是首个命中。

(iii) 块边界与契约。`FindFirstOfBlockBoundaries` 在长 1000 和 4099 的输入中把命中放在 15、16、17、63、64、65、255、256、257 等位置，覆盖 NEON 的 16 字节块、AVX-512 的 64 字节块和 `avx512_probe` 的 256 字节组的边界，并用 200 组随机输入和随机 needle 集合对照。`FindFirstOfEmptyAndRepeatedNeedles` 检查空 needle 集合和重复 needle。

(iv) 保护页。`FindFirstOfGuardPage` 让输入末端紧贴不可访问页，长度取 0..129 以及 255、256、257、319、320、321，分别检查不命中和末字节命中。任何越过 `input.size()` 的整块 load 都会触发 SIGSEGV。

```sh
./build/release/labs/02_masks/ch02_test --gtest_filter='Ch02.*'
```

NEON 实现可以交叉编译并在 qemu 下运行（`make aarch64`），本章的 NEON 代码已在 qemu 下验证正确性。

## 练习

#### 练习 `find_all_of`（推荐）

在 `exercises.cpp` 中实现 `find_all_of_scalar` 与本机对应的原生版本，按递增顺序返回所有命中位置。AVX-512 版本每块用 `match4` 的同类写法得到 mask，再用 `emit_positions` 写出位置。NEON 版本每块用 `nibble_mask` 得到重复位 mask，再调用你实现的 `positions_of`。`positions_of` 只做标量位运算，在 x86 上也能测试，`Ch02Exercise.PositionsOf` 穷举它的全部 65536 种合法输入。输出缓冲可以先按 `input.size()` 分配，最后再缩到命中个数。动手前可以先做下面的思考题 `repeated_bits`，它用一个具体的 mask 演示 `positions_of` 要解决的问题。完成后 `Ch02Exercise.PositionsOf` 与 `Ch02Exercise.FindAllOf` 会从 skipped 变为实际检查。

#### 练习 `count_of`（实践）

实现 `count_of_scalar` 与 `count_of_native`，只统计命中个数。测试在任何机器上都调用 `count_of_native`，所以在 x86 上它要先用 `cpu::avx512bw()` 检查，不支持时退回 `count_of_scalar`，AVX-512 部分写成另一个带 `target("avx512f,avx512bw")` 的函数。AVX-512 上每块对 mask 做一次 `std::popcount`。NEON 上比较结果 0xFF 在回绕运算中等于 -1，所以 `vsubq_u8(acc, eq)` 让命中 lane 的字节计数加 1。每个字节计数最多累加 255 块，之后要按第 1 章的方法倒出到更宽的累加器。完成后对照 `find_all_of`。计数不写任何位置，循环次数也不随命中数变化。`Ch02Exercise.CountOf` 用全部命中的 70000 字节输入检查累加器的倒出。

#### 练习 `repeated_bits`（思考）

设 NEON 块中只有 lane 2 命中，`nibble_mask` 得 `0xF00`。对它直接执行 `emit_positions` 的循环并输出 `countr_zero(m) / 4`，写出每一轮的 `m` 与输出。说明为什么同一位置被报告了 4 次，再分别用 2.6 节的两种修正重写这几轮。

#### 练习 `index_density`（思考）

设 n = 4096，位图占 512 字节，每个下标占 8 字节。分别写出全不命中、1% 命中和全部命中时 `find_all_of` 输出的字节数。求出下标列表比位图更小的命中密度上界，并说明为什么稀疏输入适合输出下标、密集输入更适合保留位图交给下一阶段。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 广播 needle | `_mm512_set1_epi8` | `vdupq_n_u8` |
| 字节相等比较 | `_mm512_cmpeq_epi8_mask`（结果为 mask） | `vceqq_u8`（结果为向量） |
| 合并比较结果 | `_kor_mask64` | `vorrq_u8` |
| 存在性测试 | `_kortestz_mask64_u8` | `vmaxvq_u8` |
| 转成整数 | `_cvtmask64_u64` | `vshrn_n_u16` + `vget_lane_u64`（`nibble_mask`） |
| 紧凑位图 | 比较结果本身 | `vandq_u8` + `vaddv_u8` / `vpaddq_u8`（`movemask16` / `movemask64`） |
| 最低置位 | `std::countr_zero`（`tzcnt`） | `std::countr_zero`（`rbit` + `clz`） |

两列的差别集中在"转成整数"与"紧凑位图"两行。AVX-512 的比较结果已经是位图，NEON 要花额外指令构造它。

## 延伸阅读

- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html)：查 `_mm512_cmpeq_epi8_mask`、`_kor_mask64`、`_kortestz_mask64_u8` 的定义，它们在 Compare 与 Mask 类别中。
- [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：查 `vshrn_n_u16`、`vmaxvq_u8`、`vpaddq_u8` 的语义与对应 A64 指令。
- [Porting x86 vector bitmask optimizations to Arm NEON](https://community.arm.com/arm-community-blogs/b/infrastructure-solutions-blog/posts/porting-x86-vector-bitmask-optimizations-to-arm-neon)：Arm 社区博客，介绍 `vshrn` 重复位 mask 在生产代码移植中的用法，以及遍历时去重的处理。
- [std::countr_zero（cppreference）](https://en.cppreference.com/w/cpp/numeric/countr_zero)：C++20 位操作函数的契约，包括参数为 0 时的返回值。
