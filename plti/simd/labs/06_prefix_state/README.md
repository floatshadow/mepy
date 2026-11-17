# 第 6 章 · 前缀计算与块级状态

第 1 至 4 章的 kernel 大多逐元素独立：第 i 个输出只看第 i 个输入，或者只看同一块里的一小片。本章处理输出依赖全部前驱的计算。delta 解码的第 i 个值是前 i + 1 个差值之和，字符串内外的判断取决于此前出现过几个引号，括号深度取决于此前所有括号。逐个元素处理时，这些计算各是一条长度为 n 的依赖链。

本章用两个工具拆开这条链。第一个是树形 doubling：块内的前缀用 log2(W) 层移位与运算算出，W 是一块的 lane 数。第二个是块级摘要：一块数据对状态的作用压缩成一个小值，块与块之间只传这个值。我们实现 uint32 delta 解码、64 位位图上的 prefix XOR 和单类型括号的深度摘要。第 12 章用本章的 prefix XOR 判断字节是否位于字符串内部。

先修：第 2 章（mask 与位图）、第 5 章（压缩与偏移）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、各实现的声明和 `*_impls()` 列表 |
| `scalar.cpp` | 标量参考、prefix XOR 的 shift-doubling 实现、括号摘要 |
| `x86.cpp` | AVX-512F delta 解码、PCLMULQDQ prefix XOR |
| `neon.cpp` | NEON delta 解码 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 差分测试、穷举测试与随机切分测试 |

```sh
cmake --build --preset release && ./build/release/labs/06_prefix_state/ch06_test
```

## 6.1 归约与 scan

归约（reduction）把一列数合成一个值，scan 保留每个位置的部分结果。对 `[3, 1, 4, 2]` 求和，归约只得到 10。inclusive scan 的第 i 个输出包含第 i 个输入，得到 `[3, 4, 8, 10]`。exclusive scan 的第 i 个输出只含第 i 个之前的输入，得到 `[0, 3, 4, 8]`。位置 0 没有前驱，开头的 0 是加法的单位元。一个运算的单位元 e 与任何 x 运算后仍得到 x，加法的单位元是 0，乘法的单位元是 1。

scan 的用途来自它保留的位置信息。第 5 章的压缩要知道每个保留元素写到哪个偏移，这个偏移是保留标志的 exclusive scan。delta 解码是差值的 inclusive scan。状态传播（例如引号奇偶性）是翻转标志在 XOR 下的 scan。

串行写法从左到右累加，第 i 个输出等第 i - 1 个输出算完。树形 doubling 改为分层计算：第 s 层（s = 1, 2, 4, ...）让每个位置加上距离 s 处的前驱，距离超出开头时加单位元。下表是 `[3, 1, 4, 2]` 的两层计算。

| | 位置 0 | 位置 1 | 位置 2 | 位置 3 |
|---|---|---|---|---|
| 输入 | 3 | 1 | 4 | 2 |
| 距离 1 | 3 + 0 = 3 | 1 + 3 = 4 | 4 + 1 = 5 | 2 + 4 = 6 |
| 距离 2 | 3 + 0 = 3 | 4 + 0 = 4 | 5 + 3 = 8 | 6 + 4 = 10 |

表中每一层只读上一层的快照，所以一层内的四次加法互不依赖，可以用一条向量加法完成。距离 1 这一层之后，位置 i 是输入在 [i - 1, i] 上的和，距离 2 之后是 [i - 3, i] 上的和。一般地，距离为 s 的一层把覆盖长度从 s 翻倍到 2s，W 个 lane 需要 log2(W) 层。

每一层在向量上是"整体向高 lane 移 s 个，再与原值相加"。移位空出的低 lane 必须填运算的单位元：加法填 0，乘法填 1，XOR 填 0，取最小值填该类型的最大值。填错单位元会让开头几个位置混入不存在的前驱。例如上表距离 1 这一层，位置 0 补 0 后仍是 3。若只在这一层误补 1，位置 0 会变成 4，距离 2 那层又把它加到位置 2 上，最终输出是错误的 `[4, 4, 9, 10]`。

移位必须跨越整个寄存器。AVX-512 有一类字节移位只在每个 128 位子块内部移动，例如 `_mm512_bslli_epi128`。用它做 doubling，每个子块得到自己的局部前缀，子块 1 的第一个元素收不到子块 0 的和。这一步搬运无法省略，要么改用跨整个寄存器的移位，要么在子块内 scan 之后再补一轮子块之间的 scan。练习 `prefix_sum_u8` 要求后一种做法。

## 6.2 整数 delta 解码

delta 编码把单调序列存成相邻差值，例如把文档编号 `[100, 103, 104, 108]` 存成 `[100, 3, 1, 4]`。解码就是 inclusive scan。调用者常常把输入分成若干 chunk 依次传入，所以契约带一个 carry，即上一个 chunk 的最后一个解码值。

```cpp file=kernels.hpp
// out[i] = carry + in[0] + ... + in[i]，按模 2^32 回绕。返回最后一个输出值，
// 空输入返回 carry，它就是下一个 chunk 的 carry。
// 要求 out.size() >= in.size()，in 与 out 相同或完全不重叠。
```

回绕语义让契约对任意 uint32 输入都有定义，标量与 SIMD 的 32 位加法都按模 2^32 计算。标量参考直接累加：

```cpp file=scalar.cpp
std::uint32_t delta_decode_scalar(std::span<const std::uint32_t> in,
                                  std::span<std::uint32_t> out, std::uint32_t carry) {
  for (std::size_t i = 0; i < in.size(); ++i) {
    carry += in[i]; // uint32_t 加法按模 2^32 回绕
    out[i] = carry;
  }
  return carry;
}
```

`carry` 在循环中既是累加器又是返回值。每次迭代的加法都依赖上一次，依赖链长度等于 n。

AVX-512 版本一次处理 16 个 uint32。块内按 6.1 的 doubling 做四层（距离 1、2、4、8），再加上广播的 carry。我们用 `_mm512_alignr_epi32` 实现跨整个 512 位的移位，它对应指令 `valignd`。

```cpp file=x86.cpp
__attribute__((target("avx512f"))) std::uint32_t
delta_decode_avx512(std::span<const std::uint32_t> in, std::span<std::uint32_t> out,
                    std::uint32_t carry) {
  const std::size_t n = in.size();
  const __m512i zero = _mm512_setzero_si512();
  const __m512i last = _mm512_set1_epi32(15);
  __m512i c = _mm512_set1_epi32(static_cast<int>(carry)); // 16 个 lane 都是 carry
  std::size_t i = 0;
  for (; n - i >= 16; i += 16) {
    __m512i x = _mm512_loadu_si512(in.data() + i);
    // alignr(x, zero, 16 - k) 取拼接 x:zero 的 lane 16-k..31-k，即把 x 向高 lane 移 k 个，
    // 低 k 个 lane 补加法单位元 0。四步之后 lane j 是 in[i]..in[i + j] 之和。
    x = _mm512_add_epi32(x, _mm512_alignr_epi32(x, zero, 15));
    x = _mm512_add_epi32(x, _mm512_alignr_epi32(x, zero, 14));
    x = _mm512_add_epi32(x, _mm512_alignr_epi32(x, zero, 12));
    x = _mm512_add_epi32(x, _mm512_alignr_epi32(x, zero, 8));
    // 块内 scan 不依赖 c，跨块的循环携带依赖只有下面的加法与广播。
    x = _mm512_add_epi32(x, c);
    _mm512_storeu_si512(out.data() + i, x);
    c = _mm512_permutexvar_epi32(last, x); // 把 lane 15 广播到全部 lane
  }
  carry = static_cast<std::uint32_t>(_mm_cvtsi128_si32(_mm512_castsi512_si128(c)));
  return delta_decode_scalar(in.subspan(i), out.subspan(i), carry);
}
```

`_mm512_alignr_epi32(a, b, imm)` 把 `a` 放在高半、`b` 放在低半，拼成 32 个 lane，再取从 lane `imm` 开始的 16 个。以 `a = x`、`b = zero`、`imm = 16 - k` 调用时，结果的 lane j 是拼接中的 lane j + 16 - k。j < k 时它落在 `zero` 中，j >= k 时它是 `x[j - k]`。整体效果是把 `x` 向高 lane 移 k 个并在低端补 0。下图是 k = 1（`imm = 15`）的情形。

```text
拼接的 lane 号    0  1 ... 14  15 | 16    17    ...  30     31
内容              zero[0..15]     | x[0]  x[1]  ...  x[14]  x[15]
取 lane 15..30    0, x[0], x[1], ..., x[14]
```

图中竖线左边是低半 `zero`，右边是高半 `x`。从 lane 15 开始取 16 个，第一个落在 `zero` 的最后一个 lane，其余 15 个是 `x[0..14]`，`x[15]` 被移出。我们写了一个小程序确认这个顺序：`x` 的 16 个 lane 为 100..115 时，`_mm512_alignr_epi32(x, zero, 15)` 得到 `[0, 100, 101, ..., 114]`，`imm = 12` 得到 `[0, 0, 0, 0, 100, ..., 111]`。测试 `Ch06.DeltaDecodeOneHot` 用只有一个 1 的输入检查同一件事，操作数写反时 1 会出现在错误的位置。

四层之后，lane j 是本块 `in[i]` 到 `in[i + j]` 之和，再加 `c` 就是最终输出。`_mm512_permutexvar_epi32(last, x)` 按下标向量 `last` 从 `x` 中选 lane，`last` 的 16 个下标都是 15，于是结果的每个 lane 都是本块最后一个输出。这个向量直接作为下一块的 `c`，carry 一直留在向量寄存器中。

循环结束后，`_mm512_castsi512_si128(c)` 把 `c` 当作它的低 128 位使用，不生成指令，`_mm_cvtsi128_si32` 再把 lane 0 取到通用寄存器。`c` 的 16 个 lane 相等，取 lane 0 即可。不足 16 个的尾部元素交给 `delta_decode_scalar`，以这个值作为 carry。

我们不在块内使用 `_mm512_bslli_epi128`。按 6.1 的分析，它在 lane 3 与 4、7 与 8、11 与 12 之间断开，四层之后只得到四个局部前缀，还要补一轮子块之间的 scan。`valignd` 一次跨过全部 16 个 lane，没有这一步。另一种被拒绝的做法是每块把 lane 15 取到通用寄存器、在下一块再广播回来。这样做会把一次向量到通用寄存器的搬运和一次反向搬运放在跨块依赖链上。向量与通用寄存器之间搬运的代价见 9.3 节。

NEON 版本一次处理 4 个 uint32，只需要距离 1、2 两层。`vextq_u32(a, b, n)` 把 `a` 放在低半、`b` 放在高半，取从 lane `n` 开始的 4 个。它的操作数顺序与 `valignd` 相反，零向量写在第一个参数。

```cpp file=neon.cpp
std::uint32_t delta_decode_neon(std::span<const std::uint32_t> in, std::span<std::uint32_t> out,
                                std::uint32_t carry) {
  const std::size_t n = in.size();
  const uint32x4_t zero = vdupq_n_u32(0);
  uint32x4_t c = vdupq_n_u32(carry);
  std::size_t i = 0;
  for (; n - i >= 4; i += 4) {
    uint32x4_t x = vld1q_u32(in.data() + i);
    // vextq_u32(zero, x, 4 - k) 取拼接 zero:x 的 lane 4-k..7-k，即把 x 向高 lane 移 k 个。
    x = vaddq_u32(x, vextq_u32(zero, x, 3));
    x = vaddq_u32(x, vextq_u32(zero, x, 2));
    x = vaddq_u32(x, c);
    vst1q_u32(out.data() + i, x);
    c = vdupq_laneq_u32(x, 3); // 把 lane 3 广播到全部 lane
  }
  return delta_decode_scalar(in.subspan(i), out.subspan(i), vgetq_lane_u32(c, 0));
}
```

以 `in = [3, 1, 4, 2]`、`carry = 100` 为例。`vextq_u32(zero, x, 3)` 得到 `[0, 3, 1, 4]`，相加后 `x = [3, 4, 5, 6]`。`vextq_u32(zero, x, 2)` 得到 `[0, 0, 3, 4]`，相加后 `x = [3, 4, 8, 10]`，与 6.1 的表一致。加上 `c` 得到 `[103, 104, 108, 110]`，`vdupq_laneq_u32(x, 3)` 把 110 广播为下一块的 `c`。

| | AVX-512F | NEON |
|---|---|---|
| 每块 lane 数 | 16 | 4 |
| doubling 层数 | 4（距离 1、2、4、8） | 2（距离 1、2） |
| 跨 lane 移位 | `_mm512_alignr_epi32(x, zero, 16 - k)` | `vextq_u32(zero, x, 4 - k)` |
| 广播最后一个 lane | `_mm512_permutexvar_epi32` | `vdupq_laneq_u32` |

表中两列的结构相同，差别只在 lane 数和移位 intrinsic 的操作数顺序。

两个实现的循环携带依赖都只剩 carry 这一条。块内的 load、移位与加法只依赖本块输入，下一块的这些操作可以与本块重叠执行。每块串在依赖链上的只有"加 `c`"和"广播最后一个 lane"两条指令。标量版本每个元素在依赖链上放一次加法，AVX-512 版本每 16 个元素放一次加法与一次 `vpermd`。依赖链与吞吐量的测量方法在第 8 章讨论，本章不给性能数字。

## 6.3 位图上的 prefix XOR

把字节流的某种事件压成位图后，状态传播变成位运算。设 q 的 bit i 为 1 表示位置 i 发生一次状态翻转，例如遇到一个有效引号。到位置 i 为止的状态是翻转次数的奇偶性，也就是 q 的 bit 0..i 的 XOR。这就是 XOR 下的 inclusive scan，记作 prefix XOR。

我们先写逐位的参考实现，它直接照定义计算：

```cpp file=scalar.cpp
std::uint64_t prefix_xor_serial(std::uint64_t q) {
  std::uint64_t out = 0, state = 0;
  for (unsigned i = 0; i < 64; ++i) {
    state ^= (q >> i) & 1;
    out |= state << i;
  }
  return out;
}
```

`state` 是当前奇偶性。每一步先把 bit i 的翻转并入 `state`，再写进输出的 bit i，所以输出包含当前位置的翻转。这个约定称为 inclusive。在引号的例子里，开引号所在位置的状态已经是"在字符串内"，闭引号所在位置的状态已经是"在字符串外"。需要"读当前字节之前的状态"时，应使用 exclusive 版本，练习 `inclusive_boundary` 讨论两者的换算。

64 位整数本身就是一个有 64 个 1 位 lane 的向量，6.1 的 doubling 可以直接套用。距离 s 的一层是 `q ^= q << s`。左移把低位移向高位，空出的低位补 0，0 正是 XOR 的单位元。移出第 63 位的位被丢弃，这在 unsigned 上是有定义的行为。

```cpp file=scalar.cpp
std::uint64_t prefix_xor(std::uint64_t q) {
  // 不变量：以 s 为移位量的一步之后，bit i 是 q 在 [i - 2s + 1, i] 内各位的 XOR。
  q ^= q << 1;
  q ^= q << 2;
  q ^= q << 4;
  q ^= q << 8;
  q ^= q << 16;
  q ^= q << 32;
  return q;
}
```

六步之后窗口长度为 64，覆盖 bit 0..i 的全部位置。下面用 8 位示意这个过程，8 位只需前三步。取 `q = 0b00100100`，bit 2 与 bit 5 各翻转一次。

| 步骤 | 8 位结果 | bit i 的含义 |
|---|---|---|
| 输入 | `00100100` | 位置 i 是否翻转 |
| `q ^= q << 1` | `01101100` | [i - 1, i] 内翻转次数的奇偶 |
| `q ^= q << 2` | `11011100` | [i - 3, i] 内翻转次数的奇偶 |
| `q ^= q << 4` | `00011100` | [i - 7, i] 内翻转次数的奇偶 |

最后一行中状态 1 覆盖 bit 2..4：bit 2 处进入，bit 5 处离开，bit 5 本身已经是 0。中间两行的高位看起来杂乱，它们记录的是长度有限的窗口，最后一步之后窗口覆盖到开头，杂乱的位相互抵消。64 位版本的中间值同样如此，例如对 `q = 0x24`，第三步之后的值是 `0x1C1C`，六步之后才是 `0x1C`。

## 6.4 块接口与跨块状态

调用者把输入分成若干块处理时，每块的位图只有 64 位，状态必须从上一块传进来。最后一块常常不满 64 个位置，所以块接口还要带一个有效宽度。

```cpp file=kernels.hpp
// 一块位图的 prefix XOR。只有 bits 的低 width 位有效，width 属于 0..64。
// carry 是块开始前的状态。输出 bits 的低 width 位是各位置的状态（含该位置的翻转），
// 高位为零。输出 carry 是块末状态。
struct Prefix {
  std::uint64_t bits;
  bool carry;
};
Prefix prefix_xor_block(std::uint64_t bits, unsigned width, bool carry);
```

块前状态为 s 时，块内每个位置的状态是 s 与块内 prefix XOR 的 XOR。s = 0 时什么都不变，s = 1 时整块取反，所以只需再 XOR 一个全 0 或全 1 的字。块末状态是 s 与块内翻转总数奇偶性的 XOR，奇偶性由 `std::popcount` 给出。

```cpp file=scalar.cpp
Prefix prefix_xor_block(std::uint64_t bits, unsigned width, bool carry) {
  // width == 64 时 1 << 64 是未定义行为，单独处理。
  const std::uint64_t valid = width >= 64 ? ~std::uint64_t{0} : (std::uint64_t{1} << width) - 1;
  const std::uint64_t q = bits & valid;
  const std::uint64_t enter = carry ? ~std::uint64_t{0} : 0;
  // prefix_xor(q) 在 width 以上的位等于整块奇偶性，必须清掉。
  const std::uint64_t states = (prefix_xor(q) ^ enter) & valid;
  return {states, carry != ((std::popcount(q) & 1) != 0)};
}
```

函数先用 `valid` 清掉 width 以上的位，再算 prefix XOR 并按 `carry` 取反，最后再与 `valid` 相与一次。两次相与的理由不同。第一次保证无效位置的翻转不计入奇偶性。第二次是因为 `q` 的高位虽然为 0，prefix XOR 在 width 以上的每一位仍然等于整块的奇偶性，`enter` 为全 1 时高位同样被置位。

`valid` 的写法要避开 C++ 的一个未定义行为。移位量等于或超过位宽时，`std::uint64_t{1} << 64` 的结果没有定义。若编译器照字面生成 x86 的 `shl`，该指令只取移位量的低 6 位，`1 << 64` 会算成 `1 << 0`，得到 `valid = 0`，整块被当作空块。我们对 width = 64 单独返回全 1。

三个例子：`prefix_xor_block(0b0101, 4, false)` 返回 `bits = 0b0011`、`carry = false`，两次翻转之后回到 0。同一输入以 `carry = true` 进入时整块取反，返回 `bits = 0b1100`、`carry = true`。`prefix_xor_block(0b0001, 4, false)` 中 `prefix_xor(q)` 是全 1，第二次相与把它截成 `0b1111`，块末状态为 true。若省掉第二次相与，输出会在 bit 4..63 带上 60 个多余的 1。

这个接口体现了块级状态的一般形式。块内计算不依赖进入状态，进入状态在最后以一次 XOR 作用上去，块与块之间只传一个 bit。

## 6.5 用无进位乘法计算 prefix XOR

x86 的 `pclmulqdq` 指令计算两个 64 位数的无进位乘法（carry-less multiplication，CLMUL）。它把两个数看作 GF(2) 上的多项式相乘：竖式乘法照常移位，但各部分积用 XOR 合并，不产生进位。乘积有 127 位，第 i 位是所有满足 j + k = i 的 `a[j] & b[k]` 的 XOR。"GF(2) 上的多项式"指把 bit i 看作 x^i 的系数，系数只取 0 或 1，系数相加就是 XOR。

例如 `0b11` 乘 `0b11`，两个部分积是 `0b011` 与 `0b110`。普通乘法把它们相加，bit 1 产生的进位一直传到 bit 3，得 `0b1001` = 9。无进位乘法把它们 XOR，bit 1 上的两个 1 相互抵消，得 `0b101` = 5。用多项式写就是 (x + 1)(x + 1) = x^2 + 2x + 1，系数 2 在 GF(2) 中为 0，结果是 x^2 + 1。

令 `b` 为全 1。对 i < 64，`b[i - j]` 对每个 0 <= j <= i 都是 1，所以乘积的第 i 位是 `a[0] ^ a[1] ^ ... ^ a[i]`，正好是 prefix XOR。乘积高 64 位中的 bit 64 + t 是 `a[t + 1] ^ ... ^ a[63]`，本节不用。对 `q = 0x24`，部分积是 `0xFF...FC`（bit 2 起全 1）与 `0xFF...E0`（bit 5 起全 1），两者 XOR 的低 64 位是 `0x1C`，与 6.3 的结果一致。

```cpp file=x86.cpp
__attribute__((target("pclmul,sse2"))) std::uint64_t prefix_xor_clmul(std::uint64_t q) {
  const __m128i a = _mm_set_epi64x(0, static_cast<long long>(q));
  const __m128i ones = _mm_set1_epi8(-1);
  // 立即数 0 选两个操作数的低 64 位相乘。乘积的 bit i (i < 64) 是 q 的 bit 0..i 的 XOR。
  const __m128i product = _mm_clmulepi64_si128(a, ones, 0);
  return static_cast<std::uint64_t>(_mm_cvtsi128_si64(product));
}
```

`_mm_set_epi64x(0, q)` 把 `q` 放进 128 位寄存器的低 64 位。`_mm_clmulepi64_si128` 的立即数的 bit 0 与 bit 4 分别选择第一、第二个操作数的高或低 64 位，0 表示都取低 64 位。`_mm_cvtsi128_si64` 取回乘积的低 64 位。

这个版本把六次移位与 XOR 换成一次乘法，代价是一次通用寄存器到向量寄存器的搬运和一次反向搬运。哪个版本更快取决于具体 CPU 上 `pclmulqdq` 的延迟与吞吐量，以及调用处的数据已经在哪类寄存器中，本章不做测量。`prefix_xor_impls()` 在 `cpu::pclmul()` 为真时才加入这个实现，PCLMULQDQ 是独立于 AVX-512 的扩展。

AArch64 上对应的指令是 `vmull_p64`（PMULL），它属于 Crypto/AES 扩展而不在 NEON 基线中，使用前要单独检测 `HWCAP_PMULL`，本章不实现它。

## 6.6 状态转换摘要的代数

前几节的 carry 可以推广。把状态集合记作 S，一块数据对状态的作用是一个函数 f: S → S。先处理块 A 再处理块 B，作用是复合 f_B ∘ f_A，方向不能颠倒。函数复合满足结合律，所以任意多块的总作用可以按任意的二叉树合并，6.1 的树形 doubling 也适用于这类函数。

这个推广有代价。f 要能用一个小值表示，并且复合要能在这个表示上直接计算。引号奇偶性只有两个状态，f 要么是恒等、要么是取反，一个 bit 就够，复合就是 XOR。一般的 lexer 有更多状态，也要产生 token 输出。若直接存一张 |S| 项的转换表，组合两张表的成本可能超过逐字符处理。所以每种应用都要找自己的紧凑摘要，并证明它足以决定下一块的行为。

括号深度是比奇偶性更丰富的例子。只考虑一种括号 `(` 与 `)`，状态是当前深度 h >= 0，外加一个"已出错"状态，出错指某处深度降到 0 以下。一块括号串的作用由两个数决定：总深度变化 d，以及所有前缀（含空前缀）中深度变化的最小值 m。

```cpp file=kernels.hpp
struct Summary {
  int delta;
  int min_prefix;
  bool operator==(const Summary &) const = default;
};
inline constexpr Summary identity_summary{0, 0};
```

摘要 (d, m) 表示的函数是：若 h + m < 0 则出错，否则输出 h + d。理由如下。以深度 h 进入时，块内每个前缀处的深度是 h 加上该前缀的深度变化。这些深度中的最小值是 h + m，所以"某处低于 0"等价于 h + m < 0。块末深度是 h + d。二者都只依赖 (d, m)，所以这个摘要足以恢复该块对下一块的影响。空串的摘要 (0, 0) 是单位元。

```cpp file=scalar.cpp
Summary combine(Summary a, Summary b) {
  return {a.delta + b.delta, std::min(a.min_prefix, a.delta + b.min_prefix)};
}

Summary summarize(Bytes in) {
  Summary s = identity_summary;
  for (const std::uint8_t c : in) {
    s.delta += c == '(' ? 1 : c == ')' ? -1 : 0;
    s.min_prefix = std::min(s.min_prefix, s.delta);
  }
  return s;
}

bool balanced(Summary s, int entry_depth) {
  return entry_depth + s.min_prefix >= 0 && entry_depth + s.delta == 0;
}
```

`combine(a, b)` 是先 a 后 b 的摘要。总变化直接相加。最小前缀有两种来源：前缀落在 A 内时最小值是 mA，前缀越过 A 时，它先走完 A 得到 dA，再取 B 的某个前缀，最小值是 dA + mB。复合的出错条件也由此得出：先过 A 时出错当且仅当 h + mA < 0，未出错时以深度 h + dA 进入 B，出错当且仅当 h + dA + mB < 0。两条合起来就是 h + min(mA, dA + mB) < 0。展开两种括号次序可以验证结合律：两边的 m 都是 min(mA, dA + mB, dA + dB + mC)。

`summarize` 从单位元出发，每遇到一个括号更新深度变化并刷新最小值，其他字节不改变深度。`balanced(s, h)` 判断以深度 h 进入的串是否从不低于 0，并且结束时回到 0。

以 A = `(()` 与 B = `))(` 为例。A 的前缀深度变化是 1、2、1，摘要为 (1, 0)。B 的前缀深度变化是 -1、-2、-1，摘要为 (-1, -2)。`combine(A, B) = (0, min(0, 1 - 2)) = (0, -1)`，与整体 `(()))(` 的前缀深度变化 1、2、1、0、-1、0 一致。反过来 `combine(B, A) = (0, min(-2, -1 + 0)) = (0, -2)`，m 不同，这说明组合顺序不能交换。

只保存总和 d 不够。`)(` 的总变化为 0，但第一个字节就让深度变为 -1。它的摘要是 (0, -1)，`balanced(summarize(")("), 0)` 因 0 + (-1) < 0 返回 false。若只看 d，它会与空串混同。

这个摘要只对一种括号成立。`summarize` 把 `[` 与 `]` 当作普通字节，交错的 `([)]` 与正确嵌套的 `([])` 因此得到同一个摘要 (0, 0)。即使把两种括号都计入深度，(d, m) 也无法区分这两个串，检查类型配对需要记录尚未闭合的括号序列，摘要大小随嵌套深度增长。一个摘要是否充分，要像上面那样针对具体的状态机证明。

## 测试

测试分三组，每组都与一个逐位或逐元素的参考对照。

delta 解码覆盖长度 0..70（跨过 NEON 的 4 与 AVX-512 的 16 的多个整块边界）以及 1000、4099，输入取满 32 位的随机数，carry 取 `0xFFFFFFF0 + n`，和会多次回绕。每个长度同时检查返回值和原地调用。`DeltaDecodeChunked` 把 300 个元素做 50 次随机切分，每次至多 9 个 chunk，逐段调用并传递返回值，拼接结果等于一次处理整体。`DeltaDecodeOneHot` 检查移位方向，`DeltaDecodeGuardPage` 把输入放在保护页之前，确认整块 load 不越过末尾。

prefix XOR 对 width <= 12 做穷举：q 取 0..4095 的全部值，分别放在低 12 位和高 12 位（`q << 52`），后者检查移出第 63 位的位被正确丢弃。另有 10000 个随机 64 位输入。`prefix_xor_block` 在 width = 0、1、2、31、63、64 与两种 carry 下与逐位参考对照，输入的 width 以上的位也随机置位。`PrefixXorBlockRandomSplits` 把 640 位的位流做 1000 次随机切分，每块宽度 0..64，传递 carry 后逐位比较，并检查每块输出的高位为零。

括号摘要检查 6.6 中的全部手算例子，以及 1000 组随机输入上的两段切分、单位元和结合律。

```sh
./build/release/labs/06_prefix_state/ch06_test --gtest_filter='Ch06.*'
```

## 练习

#### 练习 `bracket_tree`（推荐）

在 `exercises.cpp` 中实现 `summarize_chunks(in, cut_points, tree)`：按切点把 `in` 切成若干块（切点可以重复，块可以为空），分别 `summarize`，再按 `tree` 合并。`Tree::left` 是 `((s0 · s1) · s2) · ...`，`Tree::right` 是 `s0 · (s1 · (s2 · ...))`，`Tree::balanced` 递归地把块列表对半分。测试 `Ch06Exercise.BracketTree` 生成 1000 组随机输入与切分，检查三种树都等于 `summarize(in)`。完成后说明三种树给出同一结果只用到结合律，没有用到交换律，并指出 `Tree::balanced` 的哪些合并可以同时进行。

#### 练习 `prefix_sum_u8`（实践）

实现 `prefix_sum_u8_scalar` 与本机对应的原生版本，计算字节的 inclusive 前缀和，按模 256 回绕。NEON 每块 16 字节，用 `vextq_u8(zero, x, 16 - k)` 做距离 1、2、4、8 四层。AVX-512 每块 64 字节，要求块内移位只用 `_mm512_bslli_epi128`，它只在 128 位子块内移位，四层之后得到四个局部前缀。再补一轮子块之间的 scan，步骤如下。

(i) 用 `_mm512_shuffle_epi8(x, _mm512_set1_epi8(15))` 把每个子块的最后一个字节（即该子块的总和）广播到整个子块。(ii) 对四个子块总和做 exclusive scan。整个向量向高处移 m 个子块可以写成 `_mm512_alignr_epi64(v, zero, 8 - 2m)`，它与 6.2 的 `valignd` 同理，只是以 64 位为单位。(iii) 把结果加回 x，再加上前一块的 carry 向量。carry 向量的 64 个字节都等于前一块的最后一个输出，可以先按 (i) 广播每个子块的最后一个字节，再用 `_mm512_shuffle_i32x4(t, t, 0xFF)` 把子块 3 复制到四个子块。按字节任意选取的 `_mm512_permutexvar_epi8` 需要 AVX-512VBMI，不在本练习的扩展范围内。

`_mm512_bslli_epi128` 与 `_mm512_shuffle_epi8` 属于 AVX-512BW，`prefix_sum_u8_impls()` 在 `cpu::avx512bw()` 为真时才加入这个版本，`exercises.cpp` 中的函数已标注 `target("avx512f,avx512bw")`。手算一个 64 字节全为 1 的输入，确认子块 3 的第一个输出是 49。测试 `Ch06Exercise.PrefixSumU8` 检查这个输入、一个回绕的小例子，以及长度 0..70、128、129、1000 的随机输入。

#### 练习 `inclusive_boundary`（思考）

本章的 `prefix_xor` 是 inclusive 的：输出包含当前位置的翻转。对字符串 `a"bc"d`，令 q 标出两个引号，写出 `prefix_xor(q)` 的低 6 位，指出开引号和闭引号各自被算作字符串内还是字符串外。若需要"当前字节之前"的状态，给出由 inclusive 结果与 q 计算 exclusive 结果的一条位运算，以及块接口中进入状态应当如何注入。

#### 练习 `bracket_simd`（延伸）

把一块 64 字节的括号摘要向量化：把 `(` 映射为 +1、`)` 映射为 -1、其他字节映射为 0，做 int8 前缀和，前缀和的最后一个元素是 d，全部前缀和的最小值再与 0 取最小值得到 m。说明块内深度变化为什么能装进 int8，以及 m 为什么还要与 0 取最小值。

## 本章 intrinsic

| 操作 | AVX-512 / x86 | NEON |
|---|---|---|
| 广播常量与零向量 | `_mm512_set1_epi32`、`_mm512_setzero_si512` | `vdupq_n_u32` |
| 连续读写 | `_mm512_loadu_si512` / `_mm512_storeu_si512` | `vld1q_u32` / `vst1q_u32` |
| 跨 lane 移位并补零 | `_mm512_alignr_epi32(x, zero, 16 - k)`（`valignd`） | `vextq_u32(zero, x, 4 - k)`（`EXT`） |
| 128 位子块内字节移位 | `_mm512_bslli_epi128` | 无对应，`vextq_u8` 本身跨整个寄存器 |
| 32 位回绕加法 | `_mm512_add_epi32` | `vaddq_u32` |
| 广播某个 lane | `_mm512_permutexvar_epi32`（`vpermd`） | `vdupq_laneq_u32` |
| 通用寄存器放入 128 位寄存器 | `_mm_set_epi64x` | 本章未用 |
| 取 lane 0 到通用寄存器 | `_mm_cvtsi128_si32` / `_mm_cvtsi128_si64` | `vgetq_lane_u32` |
| 无进位乘法 | `_mm_clmulepi64_si128`（`pclmulqdq`，需要 PCLMUL） | `vmull_p64`（PMULL，需要 Crypto/AES 扩展，本章未用） |

## 延伸阅读

- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html)：查 `_mm512_alignr_epi32`、`_mm512_permutexvar_epi32`、`_mm_clmulepi64_si128` 的伪代码，确认操作数顺序与立即数编码。
- [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：查 `vextq_u32` 与 `vmull_p64` 的定义和所需特性。
- Guy E. Blelloch, [Prefix Sums and Their Applications](https://www.cs.cmu.edu/~guyb/papers/Ble93.pdf)：scan 作为并行原语的系统介绍，包括 inclusive 与 exclusive（文中称 prescan）的定义，以及用 scan 表达压缩、分段 scan 和线性递推。
- Geoff Langdale, Daniel Lemire, [Parsing Gigabytes of JSON per Second](https://arxiv.org/abs/1902.08318)：simdjson 的论文，读其中识别字符串的部分：它用 CLMUL 计算引号位图的 prefix XOR，并在 64 字节块之间传递一个 bit 的状态。
- Daniel Lemire, Leonid Boytsov, [Decoding billions of integers per second through vectorization](https://arxiv.org/abs/1209.2137)：整数压缩中的 SIMD delta 解码，比较了几种差分方式（例如相隔 4 个元素做差）对前缀和计算代价的影响。
