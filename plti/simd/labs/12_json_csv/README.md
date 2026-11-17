# 第 12 章 · JSON 结构索引与 CSV

第 4 章把 JSON 的六种结构标点分类成一张位图，第 6 章用 prefix XOR 把引号位图变成"是否在字符串内"的位图。本章把两者接起来，构建 JSON 解析的第一步：在任意切分的字节流中找出字符串外的 `{ } [ ] : ,`。中间缺的一环是转义。引号前有奇数个连续反斜杠时，它是字符串内容，不改变状态。这个奇偶性可能跨越任意多个块，本章的大部分篇幅用来把它算对。

我们先写一个逐字节的标量参考，再写两个位图版本。第一个版本用串行循环计算转义位图，第二个用加法进位一次算出整块的转义位图。两者都与标量参考做穷举的差分测试。最后一节转向 CSV：它也有引号字段，但转义规则不同，我们为它写一个标量字段边界函数，作为第 23 章项目 A（23.2 节）的起点。

先修：第 2 章（`emit_positions` 与 `movemask64`）、第 4 章（`structural64_*`）、第 6 章（prefix XOR 与块级状态）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、`JsonState`、两种转义位图函数、CSV 的 `Field`、`*_impls()` 列表与练习声明 |
| `scalar.cpp` | JSON 结构标点与 CSV 字段边界的标量参考 |
| `x86.cpp` | AVX-512BW + PCLMULQDQ 的两个位图版本 |
| `neon.cpp` | NEON 的两个位图版本 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 穷举短串、长反斜杠 run、随机切分、保护页与 CSV 测试 |
| `bench.cpp` | 串行与位并行转义位图在转义稀疏与密集输入上的对比 |

```sh
cmake --build --preset release && ./build/release/labs/12_json_csv/ch12_test
./build/release/labs/12_json_csv/ch12_bench
```

## 12.1 为什么标点分类还不够

JSON 字符串内部的逗号和括号是内容。对 `{"a,b":1}` 做第 4 章的分类，位置 0、3、6、8 处有标点，其中位置 3 的逗号在字符串 `"a,b"` 里面，不能交给后续的语法分析。所以要先知道每个位置是否在字符串内，而这取决于此前出现过多少个有效引号。

引号是否有效取决于它前面紧邻的连续反斜杠个数。反斜杠转义下一个字符，一对反斜杠 `\\` 表示一个内容反斜杠，之后的字符不再被转义。于是 `\"` 中的引号被转义，`\\"` 中的引号有效，`\\\"` 中的引号又被转义。规律是：连续 1、3 个反斜杠之后的引号被转义，2 个之后有效。只看前一个字符是不是反斜杠，会把 `\\"` 中的有效引号当作内容，此后整段输入的内外状态全部颠倒。

反斜杠 run 的长度没有上限，它可以跨过块边界，也可以跨过调用者的两个 chunk。所以每次调用之间要传递两个 bit：是否在字符串内，以及当前反斜杠 run 的奇偶性。

```cpp file=kernels.hpp
// 两次调用之间需要保留的全部状态。offset 是本 chunk 第一个字节的绝对位置。
struct JsonState {
  bool in_string = false;       // 上一个字节之后是否位于字符串内
  bool odd_backslashes = false; // 上一个字节之后，紧邻的连续反斜杠个数是否为奇数
  std::size_t offset = 0;
};

// 把 chunk 中位于字符串外的 { } [ ] : , 的绝对位置按递增顺序追加到 out，并更新 state。
// 引号前紧邻的连续反斜杠个数为奇数时，该引号被转义，不改变字符串状态。
// 反斜杠规则在字符串内外一律适用。不验证 JSON 语法。
// 任意切分输入并依次调用，out 与最终 state 都与一次处理整个输入相同。
using StructuralFn = void(Bytes chunk, JsonState &state, std::vector<std::size_t> &out);
```

契约注释的最后一句是本章所有测试的依据。函数把位置追加到调用者的 `out` 中，而不是每次返回新的 vector，这样调用者处理多个 chunk 时可以复用同一块内存。

"反斜杠规则在字符串内外一律适用"是一个设计选择。合法 JSON 中反斜杠只出现在字符串内，所以对合法输入两种规则结果相同。对非法输入，例如字符串外的 `\",`，我们仍把引号视为被转义，输出位置 2 的逗号，非法性留给后续验证。只在字符串内计数反斜杠会让转义位图依赖内外状态，而内外状态又依赖转义位图，位并行计算就无法先算一个再算另一个。

## 12.2 标量参考

标量参考逐字节维护两个状态，规则直接来自 12.1 的定义。

```cpp file=scalar.cpp
void structural_positions_scalar(Bytes chunk, JsonState &state, std::vector<std::size_t> &out) {
  for (std::size_t i = 0; i < chunk.size(); ++i) {
    const std::uint8_t x = chunk[i];
    const bool escaped = state.odd_backslashes; // 紧邻 x 之前的反斜杠个数为奇数
    // 未被转义的反斜杠使奇偶性变为奇数，被转义的反斜杠与其他字节都让它归零。
    state.odd_backslashes = x == '\\' && !escaped;
    if (x == '"' && !escaped) {
      state.in_string = !state.in_string;
    } else if (!state.in_string && ch04::is_structural_scalar(x)) {
      out.push_back(state.offset + i);
    }
  }
  state.offset += chunk.size();
}
```

`escaped` 是读 `x` 之前的奇偶性。若 `x` 是反斜杠，奇偶性翻转，所以写成 `x == '\\' && !escaped`。若 `x` 是其他字节，run 结束，奇偶性归零。有效引号翻转 `in_string`。其他字节在字符串外且是标点时输出绝对位置。

下表逐字节跟踪 `["\\",1]`，"之后"两列是处理该字节之后的状态。

| 位置 | 字节 | `escaped` | 奇偶性之后 | `in_string` 之后 | 输出 |
|---|---|---|---|---|---|
| 0 | `[` | 0 | 0 | 0 | 0 |
| 1 | `"` | 0 | 0 | 1 | |
| 2 | `\` | 0 | 1 | 1 | |
| 3 | `\` | 1 | 0 | 1 | |
| 4 | `"` | 0 | 0 | 0 | |
| 5 | `,` | 0 | 0 | 0 | 5 |
| 6 | `1` | 0 | 0 | 0 | |
| 7 | `]` | 0 | 0 | 0 | 7 |

位置 3 的反斜杠本身被转义，它把奇偶性归零，所以位置 4 的引号有效并结束字符串。把同一输入在位置 3 处切成两个 chunk，第一次调用结束时 `odd_backslashes` 为 1，第二次调用从这个值继续，结果不变。

## 12.3 位图表述

本节把标量参考改写成 64 位位图上的运算，这是 simdjson 等 SIMD JSON 解析器第一阶段的标准做法。对一块 64 个字节定义五张位图，bit i 对应块内位置 i：

- P：六种结构标点。
- Q：所有引号 `"`。
- B：所有反斜杠。
- E：位置 i 之前紧邻奇数个连续反斜杠，计数包括上一块延续过来的部分。
- U = Q & ~E：有效引号。

设 s 是块前的 `in_string`。第 6 章的 `prefix_xor(U)` 采用 inclusive 约定，它的 bit i 是 U 的 bit 0..i 的 XOR，即位置 0..i 中有效引号个数的奇偶性。所以 `inside = prefix_xor(U) ^ (s ? ~0 : 0)` 的 bit i 是处理位置 i 之后的字符串状态。结构位置是 `P & ~inside & valid`，`valid` 标出块内的有效位置，只有最后一个不满的块需要它。块末状态是 s 与 `popcount(U)` 奇偶性的 XOR。

inclusive 约定让开引号处的 `inside` 为 1，闭引号处为 0。这对本章没有影响，因为 P 与 Q 不相交，标点位置在处理前后状态相同。块末状态在 inclusive 约定下就是 `inside` 的最后一个有效位，它等于 s 与 U 的奇偶性之 XOR。换成 exclusive 约定时，标点位置的取值不变，块末状态则要在最后一个有效位上再计入该位置的引号。两种约定都可用，前提是引号自身和块末状态按同一约定处理。

下表用 16 个字节演示，位图按位置顺序书写，左边是 bit 0，`1` 表示置位，`.` 表示 0，s = 0。

| | 位置 0..15 |
|---|---|
| 输入 | `{"a,\"":[1,"]"]}` |
| P | `1..1...11.1.1.11` |
| Q | `.1...11....1.1..` |
| B | `....1...........` |
| E | `.....1..........` |
| U | `.1....1....1.1..` |
| `inside` | `.11111.....11...` |
| 结构位置 | `1......11.1...11` |

位置 5 的引号被位置 4 的反斜杠转义，不在 U 中，所以 `inside` 从位置 1 一直保持到位置 5，位置 6 的引号才结束字符串。位置 3 的逗号和位置 12 的 `]` 被 `~inside` 去掉，输出是 0、7、8、10、14、15。

P、Q、B 都是逐字节分类，`inside` 是第 6 章的 prefix XOR。剩下的 E 是本章的难点：它与 prefix XOR 一样依赖此前的字节，但规则是"连续反斜杠的奇偶性"，遇到非反斜杠就重新开始。12.4 先用串行循环算 E，12.5 再把它改成位运算。

## 12.4 第一个位图版本：串行计算 E

转义位图的接口与第 6 章的 `prefix_xor_block` 类似：输入一块反斜杠位图、有效宽度和块前奇偶性，返回 E 并更新奇偶性。

```cpp file=kernels.hpp
inline std::uint64_t escaped_serial(std::uint64_t backslash, unsigned width, bool &odd) {
  if (backslash == 0 && !odd) {
    return 0; // 没有反斜杠时 E 为 0，奇偶性保持为偶
  }
  std::uint64_t escaped = 0;
  for (unsigned i = 0; i < width; ++i) {
    escaped |= std::uint64_t{odd} << i;
    odd = ((backslash >> i) & 1) != 0 && !odd;
  }
  return escaped;
}
```

循环体就是标量参考中的两行，只是从字节换成了位。开头的提前返回处理最常见的情况：一块中没有反斜杠，上一块也没有留下奇数 run，此时 E 为 0，奇偶性仍为偶。转义稀疏的输入几乎每块都走这条路径。

AVX-512 版本的块函数先分类，再按 12.3 的公式组合位图。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) Masks classify_avx512(const std::uint8_t *p) {
  const __m512i x = _mm512_loadu_si512(p);
  return {ch04::structural64_avx512(p), _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('"')),
          _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('\\'))};
}

// 处理 p[0..63] 中的前 width 个字节，base 是 p[0] 的绝对位置。调用者保证 64 个字节可读，
// 且 width 以上的字节不是引号、反斜杠或结构标点。
template <EscapeFn *escape>
__attribute__((target("avx512f,avx512bw,pclmul"))) void
block_avx512(const std::uint8_t *p, unsigned width, std::size_t base, JsonState &state,
             std::vector<std::size_t> &out) {
  const std::uint64_t valid = width >= 64 ? ~std::uint64_t{0} : (std::uint64_t{1} << width) - 1;
  const Masks m = classify_avx512(p);
  const std::uint64_t escaped = escape(m.backslash, width, state.odd_backslashes);
  const std::uint64_t unescaped = m.quote & ~escaped & valid; // U
  // inclusive：开引号处为 1，闭引号处为 0。标点不是引号，取值与它前后的状态相同。
  const std::uint64_t inside =
      ch06::prefix_xor_clmul(unescaped) ^ (state.in_string ? ~std::uint64_t{0} : 0);
  const std::uint64_t positions = m.structural & ~inside & valid;
  const std::size_t k = out.size();
  out.resize(k + static_cast<std::size_t>(std::popcount(positions)));
  ch02::emit_positions(positions, base, out.data() + k);
  state.in_string ^= (std::popcount(unescaped) & 1) != 0;
}
```

`classify_avx512` 得到三张位图：P 来自第 4 章的两次 `vpshufb` 查表，Q 与 B 各用一次 `_mm512_cmpeq_epi8_mask`。这个 intrinsic 逐字节比较两个 64 字节向量，返回一个 64 位 mask，bit i 为 1 当且仅当两者的第 i 个字节相等，结果直接就是位图。`block_avx512` 用模板参数 `escape` 选择 E 的算法，`escaped_serial` 与 12.5 的 `escaped_bitpar` 共用其余全部代码，两个版本因此只在 E 上不同。prefix XOR 用第 6 章的 `prefix_xor_clmul`，所以 target 中带 `pclmul`，`structural_positions_impls()` 同时检查 `cpu::avx512bw()` 与 `cpu::pclmul()`。输出先按 `popcount` 扩大 `out`，再用第 2 章的 `emit_positions` 写入，避免逐个 `push_back`。

`valid` 出现两次，理由不同。在 U 上它保证块末状态只由有效位置决定。在结构位置上它防止输出不存在的位置。width = 64 时单独返回全 1，原因与第 6 章 `prefix_xor_block` 相同：`1 << 64` 是未定义行为。

`scan_avx512` 按块调用 `block_avx512`，尾部的处理如下。

```cpp file=x86.cpp
  if (i < n) {
    // 尾部复制到填零的局部块。0x00 不是引号、反斜杠或标点，不会改变任何位图。
    std::array<std::uint8_t, 64> padded{};
    std::copy_n(chunk.data() + i, n - i, padded.data());
    block_avx512<escape>(padded.data(), static_cast<unsigned>(n - i), state.offset + i, state,
                         out);
  }
```

`scan_avx512` 对完整的块直接调用 `block_avx512`，最后不足 64 字节的部分复制到填零的局部块再处理。我们不像前几章那样用标量处理尾部。标量尾部也能共享 `JsonState`，但那样长度小于 64 的输入完全不经过位图代码，`Ch12.ExhaustiveShortStrings` 对短串的整体处理与二段切分就只测到了标量参考。

填充值必须选成"什么都不是"的字节。0x00 不是引号、反斜杠或标点，所以填充位置在 P、Q、B 中都是 0，状态只由有效位置更新。假如填充值是反斜杠，尾部末尾的 run 会延伸进填充区，12.5 用 bit width 判断块末奇偶性的方法会读到错误的值。假如填充值是引号，而某处又漏掉了 `& valid`，填充引号会翻转块末状态。22.3 节比较临时缓冲、masked load 与标量尾部三种方案，并讨论填充值同样被分类带来的问题。

NEON 版本的结构相同。一块 64 字节由四个 16 字节向量组成，每张位图由第 2 章的 `movemask64` 合成。

```cpp file=neon.cpp
// 64 字节由四个 16 字节向量组成，比较结果用 movemask64 合成 64 位位图。
Masks classify_neon(const std::uint8_t *p) {
  const uint8x16_t quote = vdupq_n_u8('"');
  const uint8x16_t backslash = vdupq_n_u8('\\');
  const uint8x16_t a = vld1q_u8(p), b = vld1q_u8(p + 16);
  const uint8x16_t c = vld1q_u8(p + 32), d = vld1q_u8(p + 48);
  return {ch04::structural64_neon(p),
          ch02::movemask64(vceqq_u8(a, quote), vceqq_u8(b, quote), vceqq_u8(c, quote),
                           vceqq_u8(d, quote)),
          ch02::movemask64(vceqq_u8(a, backslash), vceqq_u8(b, backslash),
                           vceqq_u8(c, backslash), vceqq_u8(d, backslash))};
}
```

`block_neon` 与 `block_avx512` 逐行对应，只是 prefix XOR 换成第 6 章的 shift-doubling 版本 `ch06::prefix_xor`。AArch64 上的无进位乘法 `vmull_p64` 属于 Crypto 扩展，不在 NEON 基线中，第 6 章没有实现它。NEON 版本已在 qemu 下验证正确性。

## 12.5 位并行计算 E

`escaped_serial` 在有反斜杠的块上要循环 64 次。本节用整数加法的进位链一次算出整块的 E，这是 simdjson 的 odd-backslash-sequence 技巧。我们只要求它在非反斜杠位置上与 E 相同，即计算 `E & ~B`。例如 `\\"` 中位置 1 的反斜杠被位置 0 转义，E 的 bit 1 为 1，而本节的函数在这里输出 0。U 只在引号位置读取 E，而引号不是反斜杠，所以 `Q & ~E` 等于 `Q & ~(E & ~B)`。

推导分三步。(i) 一个 run 从位置 a 开始、长度为 L，占据 a..a+L-1，它之后的位置 a+L 是唯一可能被它转义的位置，转义当且仅当 L 为奇数。(ii) L 为奇数当且仅当 a 与 a+L 的奇偶性不同。(iii) 在 B 上加一个只含 bit a 的数，进位从 bit a 穿过整个 run，清掉 run 的所有位，停在 bit a+L。a+L 不是反斜杠，进位到此为止。

下表用 8 位演示 (iii)，左边是 bit 0。进位从低位流向高位，在这种写法中向右移动。

| | 位置 0..7 | 起点 a | 终点 a+L | 长度 L |
|---|---|---|---|---|
| B | `...11...` | | | |
| B + bit 3 | `.....1..` | 3 | 5 | 2 |
| B | `..111...` | | | |
| B + bit 2 | `.....1..` | 2 | 5 | 3 |

两个和完全相同，都只剩 bit 5。第一行的起点 3 与终点 5 同为奇数，长度为偶数，位置 5 有效。第二行的起点 2 是偶数，终点 5 是奇数，长度为奇数，位置 5 被转义。加法之后 run 的位已被清掉，只看和无法知道起点的奇偶性。所以我们把起点按奇偶分成两组，各自加到 B 上，每个 run 都在它之后的位置留下一个 1。偶数起点的一组保留奇数位置上的终点，奇数起点的一组保留偶数位置上的终点。不同 run 之间至少隔一个非反斜杠，进位互不干扰，所以一次加法可以同时处理一组中的全部 run。

```cpp file=kernels.hpp
inline std::uint64_t escaped_bitpar(std::uint64_t backslash, unsigned width, bool &odd) {
  constexpr std::uint64_t even_bits = 0x5555555555555555; // 偶数位置
  const std::uint64_t carry_in = odd ? 1 : 0;
  // run 的起点：本位是反斜杠，前一位不是。上一块的 run 延续到 bit 0 时，bit 0 也算起点。
  const std::uint64_t starts = backslash & ~(backslash << 1);
  // 上一块以奇数长度 k 的 run 结束时，延续到本块的 run 实际起于位置 -k，它是奇数位置，
  // 所以把 bit 0 从偶数位置中去掉。
  const std::uint64_t even_start_mask = even_bits ^ carry_in;
  const std::uint64_t even_starts = starts & even_start_mask;
  const std::uint64_t odd_starts = starts & ~even_start_mask;
  // 在 run 的起点加 1，进位穿过整个 run，落在 run 之后的第一个位置。
  const std::uint64_t even_carries = backslash + even_starts;
  std::uint64_t odd_carries = backslash + odd_starts;
  // 只有奇数位置起始的 run 延伸到 bit 63 时长度为奇数，它的进位溢出 64 位。
  const bool overflow = odd_carries < backslash;
  // 上一块的奇数 run 在 bit 0 之前结束时，bit 0 本身被转义。
  odd_carries |= carry_in;
  const std::uint64_t even_ends = even_carries & ~backslash;
  const std::uint64_t odd_ends = odd_carries & ~backslash;
  // 起点与终点奇偶不同，当且仅当 run 长度为奇数。
  const std::uint64_t escaped = (even_ends & ~even_bits) | (odd_ends & even_bits);
  if (width >= 64) {
    odd = overflow;
    return escaped;
  }
  // width 以上的位置不是反斜杠，所以 bit width 恰好表示块末的 run 长度是否为奇数。
  odd = ((escaped >> width) & 1) != 0;
  return escaped & ((std::uint64_t{1} << width) - 1);
}
```

先看块内的部分，暂时令 `carry_in = 0`。`backslash << 1` 的 bit i 是 B 的 bit i-1，所以 `starts` 是前一位不是反斜杠的反斜杠。`even_carries` 把偶数起点的 run 推到 run 之后，奇数起点的 run 原样留在结果里，`& ~backslash` 把这些残留的反斜杠位清掉，只剩各 run 之后的那一位，得到 `even_ends`。偶数起点的 run 长度为奇数当且仅当终点是奇数位置，所以取 `even_ends & ~even_bits`。奇数起点的一组条件相反，取 `odd_ends & even_bits`。

下面用 16 位演示，算法在 16 位上与 64 位相同。输入有五个 run：位置 0（偶数起点，长度 1）、3..4（奇数起点，长度 2）、6..8（偶数起点，长度 3）、11（奇数起点，长度 1）、14..15（偶数起点，长度 2，延伸到块末）。位图按位置顺序书写，左边是 bit 0。

| | 位置 0..15 |
|---|---|
| 输入 | `\"a\\"\\\"a\"a\\` |
| `even_bits` | `1.1.1.1.1.1.1.1.` |
| B | `1..11.111..1..11` |
| Q | `.1...1...1..1...` |
| `starts` | `1..1..1....1..1.` |
| `even_starts` | `1.....1.......1.` |
| `odd_starts` | `...1.......1....` |
| `even_carries` | `.1.11....1.1....` |
| `odd_carries` | `1....1111...1.11` |
| `even_ends` | `.1.......1......` |
| `odd_ends` | `.....1......1...` |
| `even_ends & ~even_bits` | `.1.......1......` |
| `odd_ends & even_bits` | `............1...` |
| `escaped` | `.1.......1..1...` |
| U | `.....1..........` |

`even_carries` 中位置 1 与 9 是偶数起点 run 的终点，位置 3、4、11 是奇数起点 run 的残留，位置 14..15 的 run 进位溢出了 16 位。`even_ends` 只剩位置 1 与 9，两者都是奇数位置，对应长度 1 与 3，全部保留。`odd_ends` 中位置 5 是奇数位置，对应长度为 2 的 run 3..4，被 `& even_bits` 去掉。位置 12 是偶数位置，对应长度 1，保留。最终四个引号中只有位置 5 的引号有效，与逐字节计数的结果一致：它前面是两个反斜杠。

跨块的情况有两种。块末的 run 长度为奇数时，下一块的 bit 0 被转义，或者 run 延续到下一块。按 (ii)，延伸到 bit 63 的 run 长度为奇数当且仅当它从奇数位置开始，这恰好是 `odd_carries` 的加法溢出。无符号加法溢出时结果按 2^64 回绕，小于任一加数，所以 `odd_carries < backslash` 就是溢出判断。下一块以 `carry_in = 1` 进入时，若 bit 0 不是反斜杠，`odd_carries |= carry_in` 直接把它标为转义。若 bit 0 是反斜杠，run 的实际起点在上一块的位置 -k，k 为奇数，所以把 bit 0 从偶数起点挪到奇数起点。

用两个 8 位块演示进位：第一块 `"a,b,\\\`，第二块 `\"],"a,"`。下表按 8 位计算，左边是 bit 0，第二块的 `odd_carries` 指 `|= carry_in` 之后的值。

| | 第一块 `"a,b,\\\` | 第二块 `\"],"a,"` |
|---|---|---|
| `carry_in` | 0 | 1 |
| `even_start_mask` | `1.1.1.1.` | `..1.1.1.` |
| B | `.....111` | `1.......` |
| `starts` | `.....1..` | `1.......` |
| `odd_starts` | `.....1..` | `1.......` |
| `B + odd_starts` | `........`，溢出 | `.1......` |
| `odd_carries` | `........` | `11......` |
| `odd_ends` | `........` | `.1......` |
| `escaped` | `........` | `........` |
| 块末 `odd` | 1 | 0 |

第一块的 run 从奇数位置 5 开始，长度 3，`B + odd_starts` 溢出，块末 `odd = 1`。第二块以 `carry_in = 1` 进入，`even_start_mask` 去掉了 bit 0，bit 0 的反斜杠因此归入奇数起点。`odd_ends` 只剩位置 1，它是奇数位置，被 `& even_bits` 去掉，所以位置 1 的引号有效。合起来是 4 个连续反斜杠，偶数个，结论正确。这个 16 字节的输入在 `Ch12.StructuralHandExamples` 中，输出是 10 与 11。`Ch12.EscapeBitmapHandExamples` 用 width = 16 与 width = 8 调用 `escaped_bitpar`，检查本节两张表的 `escaped` 与块末奇偶性。

最后一个不满的块没有溢出可读，函数改读 bit width。width 以上是填零的位置，不是反斜杠，所以末尾 run 的进位停在 bit width，该位为 1 当且仅当末尾 run 长度为奇数。这正是 12.4 要求填充值不能是反斜杠的原因。

我们没有凭推导就相信这个函数。`Ch12.EscapeBitmapsExhaustive16` 先用逐位定义检查 `escaped_serial`，再穷举 65536 种 16 位反斜杠图样，分别放在 bit 0..15 与 bit 48..63，在两种 `carry_in` 与 width = 16、64 下检查 `escaped_bitpar` 等于 `escaped_serial(...) & ~B`，并且块末奇偶性相同。放在 bit 48..63 的图样覆盖了延伸到 bit 63 的 run 与溢出。

## 12.6 两个版本的对比

`bench.cpp` 对 64 KiB 的输入测量三个实现。输入中反斜杠占 0% 或 25%，其余字节取自一个 JSON 样式的字母表。下表是 CPU 时间的中位数（µs）。条件：Intel Xeon Gold 5418Y（Sapphire Rapids），GCC 14.2，Release（`-O3`），Google Benchmark 每项重复 10 次，进程用 `taskset` 绑定在一个核上，测量时机器上有其他负载（load average 约 6 至 8，共 96 个逻辑 CPU）。

| 反斜杠比例 | `scalar` | `avx512_serial` | `avx512` |
|---|---|---|---|
| 0% | 270 | 12.5 | 16.1 |
| 25% | 264 | 127 | 13.9 |

两种输入的标点个数不同，所以同一实现在两行之间不能直接比较，应在同一行内比较。转义密集时，位并行版本比串行版本快约 9 倍，串行版本每个有反斜杠的块都要走完 64 次循环。没有反斜杠时，串行版本反而快约 1.3 倍，因为它的提前返回跳过了全部转义计算。我们临时给 `escaped_bitpar` 加上同样的提前返回再测一次（5 次重复），稀疏输入上两者的差距消失（约 13.6 µs 对 14.0 µs）。我们没有进一步测量 `escaped_bitpar` 在稀疏输入上的开销来自指令数还是来自 `odd` 这条跨块依赖链，第 8 章讨论区分两者的方法。

## 12.7 从结构标点到完整索引流

本章的输出只含六种标点，这还不足以驱动一个 JSON 解析器。完整的第一阶段还要输出每个字符串的起点，以及 `true`、`false`、`null` 和数字这类 atom 的起点。atom 起点的判定方法是：一个字符串外的非空白、非标点字节，若它前面的字节是空白、标点或闭引号，它就是一个 token 的起点。跨块时还要携带"上一块最后一个字节是否属于 atom"这一位。练习 `token_starts` 要求实现这个规则。

索引不能丢掉它不认识的字节。`[12 a]` 中的 `a` 不是合法的 JSON 值，但第一阶段必须把位置 4 作为 token 起点交给验证阶段，验证阶段才能报错。如果第一阶段只输出认识的标点和数字，`[12 a]` 会被当作 `[12]` 接受。

验证阶段要检查的 JSON 语法可以概括为一段。空白只有空格、TAB、LF、CR。value 是 string、number、object、array、`true`、`false`、`null` 之一。数组是方括号中用逗号分隔的 value 列表，对象是花括号中用逗号分隔的"字符串 key、冒号、value"列表，两者都可以为空，不允许尾随逗号，根 value 之后只能有空白。number 由可选负号、整数部分（单个 0，或非零数字后接任意数字）、可选的小数部分（小数点后至少一位数字）和可选的指数（`e` 或 `E`，可选正负号，至少一位数字）组成。字符串中不能出现未转义的控制字符，反斜杠后只能是 `"`、`\`、`/`、`b`、`f`、`n`、`r`、`t`，或 `u` 加四位十六进制数字。

所以结构索引正确不等于实现了 JSON parser。`structural_positions` 对 `[1,,2]`、`{"a" 1}`、`[01]` 和 `"\q"` 都给出正确的位置，而这四个输入都不合法：分别是多余逗号、缺少冒号、数字有前导零、非法转义。括号是否配对、UTF-8 是否合法（第 13 章）同样不在索引器的职责内。

## 12.8 CSV：相同工具，不同规则

本章的 CSV 方言规定：逗号分隔字段，字段可以用双引号包围，引号字段内的 `""` 表示一个内容引号，行尾是 LF 或 CRLF，最后一行可以没有行尾。引号字段内的逗号、LF 与 CR 都是内容。我们把空行定义为只含一个空字段的记录。

CSV 与 JSON 都用引号划定"内部"，但转义规则不同，JSON 的反斜杠规则不能照搬。CSV 中反斜杠是普通字节。`"C:\",x` 在 CSV 中是两个字段 `C:\` 与 `x`。按 JSON 规则，位置 4 的引号被转义，逗号被吞进字段，此后的内外状态全部颠倒。CSV 的转义 `""` 在合法输入上产生两次引号翻转，prefix XOR 之后的状态不变，所以第 6 章的 prefix XOR 可以直接算出引号范围，练习 `csv_quote_mask` 利用这一点。

引号奇偶性只对合法输入成立，它不能发现 `a"b` 这类未加引号的字段中出现引号的错误，也不能发现 `"a"b` 这种闭引号后紧跟普通字节的错误。验证需要一个字段状态机，它有四个状态：FieldStart（字段开头）、Unquoted（未加引号的字段内）、Quoted（引号字段内）、AfterQuote（引号字段内刚读到一个引号）。AfterQuote 只接受第二个引号（回到 Quoted）、逗号、行尾或输入结束。

字段边界函数返回每个字段的范围，引号字段的范围不含包围它的两个引号，内容中的 `""` 原样保留。反转义是独立的一步，只需把内容中的每个 `""` 换成 `"`。未加引号的字段不含引号，所以反转义不需要知道字段是否加了引号。

```cpp file=kernels.hpp
struct Field {
  std::size_t offset; // 内容的第一个字节
  std::size_t length;
  std::size_t row; // 从 0 开始的记录编号
  std::size_t column;
  bool operator==(const Field &) const = default;
};
```

输入不合法时 `csv_fields_scalar` 抛出 `CsvError`，其中记录第一个违规字节的位置。状态转移写成一个 switch：

```cpp file=scalar.cpp
    const bool separator = x == ',' || x == '\n' || x == '\r';
    switch (state) {
    case State::FieldStart:
      if (x == '"') {
        state = State::Quoted;
        start = i + 1;
      } else if (separator) {
        start = i;
        finish(i); // 空字段
      } else {
        state = State::Unquoted;
        start = i;
      }
      break;
    case State::Unquoted:
      if (x == '"') {
        throw CsvError("未加引号的字段中出现引号", i);
      }
      if (separator) {
        finish(i);
      }
      break;
    case State::Quoted:
      if (x == '"') {
        state = State::AfterQuote;
        end = i;
      }
      break;
    case State::AfterQuote:
      if (x == '"') {
        state = State::Quoted; // "" 是内容中的一个引号
      } else if (separator) {
        finish(end);
      } else {
        throw CsvError("闭引号之后不是分隔符或行尾", i);
      }
      break;
    }
```

`finish(stop)` 输出 `[start, stop)` 并按分隔符推进列号或行号。遇到字段外的 CR 时，`finish` 置位 `pending_cr`，下一个字节必须是 LF，行号在 LF 处推进。AfterQuote 读到分隔符时字段止于记录下的闭引号位置 `end`。循环结束后按状态收尾。Quoted 说明引号没有闭合，抛出错误。Unquoted 与 AfterQuote 输出最后一个字段。FieldStart 只在逗号之后（列号大于 0）输出一个空字段，行首到达末尾时不产生新记录。

以 `a,"b,""c⏎"␍⏎⏎,x`（⏎ 表示 LF，␍ 表示 CR，共 15 个字节）为例，输出五个字段，每个写作 (offset, length, row, column)：(0, 1, 0, 0) 是 `a`，(3, 6, 0, 1) 是 `b,""c⏎`，(12, 0, 1, 0) 是空行，(13, 0, 2, 0) 与 (14, 1, 2, 1) 是第三行的空字段与 `x`。

本函数一次接收整个输入。若改成按 chunk 喂入，跨 chunk 的状态是：字段状态、`pending_cr`、当前字段起点、闭引号位置、行号与列号。CRLF 可能被切在两个 chunk 之间，`pending_cr` 就是为此保留的。第 23 章项目 A（23.2 节，`CsvImporter`）从这个函数出发，把引号范围与分隔符的发现改成位图运算。

## 测试

JSON 部分的测试都以 `structural_positions_scalar` 为参考，每个原生实现都要与它给出相同的输出与最终状态。

(i) `StructuralHandExamples` 检查手算的例子，包括 12.1 中 1、2、3 个反斜杠的三种情况、未闭合引号、以反斜杠结尾的输入、字符串外的反斜杠、12.3 与 12.5 的例子。每个例子还检查全部二段切分，这一组也用来检查标量参考本身。(ii) `EscapeBitmapHandExamples` 检查 12.5 两张表的结果。`EscapeBitmapsExhaustive16` 见 12.5，另有 20000 个随机宽度与随机图样，其中约 3/4 的位是反斜杠。(iii) `ExhaustiveShortStrings` 穷举字母表 `{ " \ , a }` 上长度 0..8 的全部 87381 个串，每个串整体处理并检查全部二段切分，再在前面补 60 个 `a` 使它跨过 64 字节的块边界整体处理一次。

(iv) `BackslashRunsAcrossBlocks` 让长度 1..140 的反斜杠 run 从第二块末尾之前 0..64 个位置开始，进入 run 时分别在字符串内外，run 之后跟引号与标点。140 大于两个块，最长的 run 跨过三个块，覆盖 run 延续整块的情况。每个输入整体处理一次，再切成三段处理一次，切点在 run 中间与 run 之后。(v) `RandomChunks` 把 20000 字节的 JSON 样式输入随机切成 1..200 字节的 chunk，转义稀疏与密集各 10 个种子。(vi) `GuardPage` 把长度 0..130 的 chunk 放在保护页之前，确认整块 load 不越过末尾。

CSV 部分检查 12.8 的手算例子、CRLF 跨过 64 字节边界、空输入、空行、逗号后到达末尾的空字段，以及五种非法输入的报错位置。`CsvRandom` 随机生成 500 个合法 CSV，生成器同时记录每个字段的期望范围，内容包含引号内的逗号、LF、CR 与 `""`。

```sh
./build/release/labs/12_json_csv/ch12_test --gtest_filter='Ch12.*'
```

## 练习

#### 练习 `csv_quote_mask`（推荐）

在 `exercises.cpp` 中实现 `csv_separators_scalar` 与本机对应的原生版本：输入是符合方言的完整 CSV，按递增顺序返回引号字段外的 `,` 与 `\n` 的位置，CRLF 只报告 LF。原生版本每 64 字节一块：引号位图做 prefix XOR 得到 `inside`，按块前状态翻转，分隔符位图与 `~inside` 相与。先手算 `"a""b",c` 的引号位图与 `prefix_xor` 结果，确认 `""` 的两次翻转之后位置 6 的逗号在字段外。测试 `Ch12Exercise.CsvQuoteMask` 由 `csv_fields_scalar` 的输出推出期望的分隔位置，输入包括 `""` 横跨块边界的情况与 300 个随机 CSV。

#### 练习 `token_starts`（实践）

实现 `token_starts_scalar` 与原生版本，输出结构标点与 token 起点的并集，规则见 `kernels.hpp` 中的注释与 12.7。位图版本需要读入各位置之前的字符串状态，它等于 inclusive 结果左移一位、bit 0 补块前状态。手算 `{"k": true}` 的输出应为 0、1、4、6、10。说明为什么规则中要单独允许"有效引号"作为起点：`[1"a"]` 中位置 2 的开引号紧跟在字符串外的 `1` 之后，没有这一条它就不是起点，期望输出是 0、1、2、5。

#### 练习 `escape_parity`（思考）

一个 chunk 以 `x\\\` 结尾，下一个 chunk 以 `\"` 开头。写出第二个 chunk 中引号是否有效，以及第一次调用结束时 `JsonState::odd_backslashes` 的值。再把第二个 chunk 换成 `"` 和 `\\"`，各回答一次。指出一个只看引号前一个字节的实现在这三种情况下各给出什么结论。

#### 练习 `index_is_not_parser`（思考）

各写一个输入，使 `structural_positions` 的输出完全正确，但输入分别违反以下规则：括号配对、对象中 key 必须是字符串、数字语法、字符串转义、根 value 之后只能有空白。说明每种错误应由哪一阶段发现，以及第一阶段必须输出哪些位置，验证阶段才有机会发现它。

## 本章 intrinsic

| 操作 | AVX-512 / x86 | NEON |
|---|---|---|
| 读 64 字节 | `_mm512_loadu_si512` | 4 次 `vld1q_u8` |
| 字节相等比较得到位图 | `_mm512_cmpeq_epi8_mask` | `vceqq_u8` + `ch02::movemask64` |
| 标点分类 | `ch04::structural64_avx512`（`vpshufb` 两次查表） | `ch04::structural64_neon`（`vqtbl1q_u8`） |
| 位图 prefix XOR | `ch06::prefix_xor_clmul`（`_mm_clmulepi64_si128`） | `ch06::prefix_xor`（六次移位与 XOR） |
| 转义位图 | `escaped_bitpar`：64 位整数加法与位运算，与 ISA 无关 | 同左 |
| popcount | `std::popcount`（`popcnt`） | `std::popcount`（`cnt`） |

表中后两行是标量整数运算，两种 ISA 共用同一份代码。

## 延伸阅读

- Geoff Langdale, Daniel Lemire, [Parsing Gigabytes of JSON per Second](https://arxiv.org/abs/1902.08318)：simdjson 的论文。读第一阶段中识别转义引号（odd-length backslash sequences）、字符串范围与 pseudo-structural 字符的部分，本章 12.5 与 12.7 对应这几节。
- [simdjson](https://github.com/simdjson/simdjson)：读 `src/generic/stage1/` 下的字符串与转义扫描代码。较新的版本把 12.5 的两次加法改成一次减法加 XOR，可以与本章的写法对照推导。
- Yinan Li 等, [Mison: A Fast JSON Parser for Data Analytics](https://www.vldb.org/pvldb/vol10/p1118-li.pdf)：用位图构建 JSON 结构索引的早期工作。读其中由引号位图构造字符串 mask，以及按嵌套层次划分冒号位图的部分。
- [RFC 8259](https://www.rfc-editor.org/rfc/rfc8259)：JSON 的语法定义，12.7 的语法概括来自这里。
- [RFC 4180](https://www.rfc-editor.org/rfc/rfc4180)：CSV 的常见规范，本章方言在它的基础上允许 LF 行尾。
