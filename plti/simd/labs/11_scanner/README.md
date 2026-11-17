# 第 11 章 · Scanner 与 lexer：快进到有意义的位置

逐字节的 lexer 在每个字节上都执行一次状态分支。对于长标识符、字符串内容和注释，绝大多数字节并不改变状态，分支只是确认"还在原来的状态里"。本章把这些字节称为普通字符，把会改变状态的字节称为事件，然后让 SIMD 一次跳过一段普通字符，状态机只在事件位置上工作。完成跳过的函数称为跳跃函数，它从给定位置开始，返回第一个事件的位置。

我们为一个刻意有界的小语言写两个 lexer。`tokenize_scalar` 是逐字节状态机，作为参考实现。`tokenize_fast` 使用同一个状态机，只在三个状态下调用跳跃函数快进。本章还测量这种做法在什么输入上有效、在什么输入上变慢，并讨论输入分成多个 chunk 时状态机要保存什么。

先修：第 2 章（mask 与位置提取）、第 4 章（nibble 查表分类）。跨块状态的一般讨论见第 6 章。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 语言契约、状态机 `step`、跳跃函数的声明、标识符的 nibble 表和 `skippers_impls()` |
| `lexer.cpp` | `tokenize_scalar`、`tokenize_fast` 与 `string_end_one` |
| `scalar.cpp` | 跳跃函数与 `string_end` 的标量参考实现 |
| `x86.cpp` | AVX-512BW 跳跃函数 |
| `neon.cpp` | NEON 跳跃函数 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 差分测试、随机程序、改坏的程序与保护页测试 |
| `bench.cpp` | 四种输入上 `tokenize_scalar` 与 `tokenize_fast` 的吞吐量 |

```sh
cmake --build --preset release && ./build/release/labs/11_scanner/ch11_test
./build/release/labs/11_scanner/ch11_bench
```

## 11.1 把普通字符与事件分开

lexer 在某个状态下读到的字节分成两类。普通字符让状态机留在原状态，也不产生输出。事件让状态机转移，或者结束一个 token。哪些字节是事件取决于当前状态，所以每个状态有自己的事件集合。

| 状态 | 事件集合 | 普通字符 |
|---|---|---|
| String | 引号 `"`、反斜杠 `\` | 其余 254 个字节值 |
| LineComment | LF | 其余 255 个字节值 |
| Identifier | 不属于 `[A-Za-z0-9_]` 的字节 | `[A-Za-z0-9_]` 中的 63 个字节值 |

从表中可以看出，三个状态的事件集合互不相同，所以三个状态各用一个跳跃函数，不共用一个分类器。共用的分类器只能把三个集合的并集当作事件，而这个并集就是 Identifier 的事件集合，它包含空格、逗号等字节。例如字符串 `"hello, world"` 的内容在 String 状态下没有事件，可以一次跳过，用并集分类的跳跃函数却会在逗号和空格处各停一次。String 与 LineComment 的事件集合很小，几次相等比较就够了。Identifier 的事件集合是一个类的补集，适合用第 4 章的查表分类。

这个方案的收益取决于两个量。第一个是状态数。每个状态需要一个跳跃函数，状态越少，要写和测试的 kernel 越少。第二个是普通区间的长度。一次跳跃调用有固定开销，区间越长，这笔开销分摊到的字节越多。输入由大量短 token 组成时，每个 token 都要调用跳跃函数、切换状态并写出一个 `Token`，这些成本与 token 个数成正比，跳跃函数无法减少它们。11.7 节测量了这种情形。

scanner 只负责找出 token 边界。完整的 parser 还要维护栈、递归和上下文，它的工作量与 token 个数成正比，跳跃函数不减少 token 个数。因此 scanner 的提速不能直接当成 parser 的提速。

## 11.2 一个明确的小语言

本节的契约规定了每个字节的含义和每种错误的位置。它刻意排除了 Unicode 标识符和完整的 C++ 词法，使事件集合可以写成一张小表。

```cpp file=kernels.hpp
// ---- 小语言的契约 ----
// 输入视为字节序列。
//   identifier  [A-Za-z_][A-Za-z0-9_]*
//   integer     [0-9]+，其后紧跟 [A-Za-z_] 是错误（例如 12ab、0x1F）
//   symbol      ( ) , ; 各自成一个长度为 1 的 token
//   string      "..."，反斜杠使下一个字节不结束字符串；内容可以是任意字节，
//               包括 LF、控制字符与非 ASCII。token 范围包含两端引号
//   注释        // 到 LF 为止，LF 本身是空白；内容可以是任意字节；可以在 EOF 结束
//   空白        空格、TAB、LF、CR
// 字符串和注释之外出现其他字节（包括非 ASCII、单独的 /）是错误。
enum class Kind : std::uint8_t { identifier, integer, symbol, string };

struct Token {
  Kind kind;
  std::size_t offset, length;
  bool operator==(const Token &) const = default;
};
```

`Token` 只记录种类、起点和长度，不复制 token 的内容。lexer 因此不分配字符串，调用者需要内容时再从输入中按范围读取。

契约中有两个设计选择。(i) 字符串内容允许任意字节，包括 LF 与控制字符。String 状态的事件集合因此只有引号和反斜杠两个字节。如果语言像 JSON 那样禁止字符串中的控制字符，事件集合要加上 `x < 0x20`，跳跃函数多一次比较，状态机多一种错误。(ii) 整数后紧跟字母或下划线是错误。另一种选择是把 `12ab` 切成整数 `12` 与标识符 `ab`，状态机写起来更简单。我们拒绝它，因为 `0x1F` 会被静默地读成整数 `0` 与标识符 `x1F`，这种误读到 parser 阶段才可能暴露。

错误一律抛出 `LexError`，它派生自 `std::invalid_argument`，消息与 `offset()` 都给出绝对字节位置。非法字节报告该字节的位置，整数后的字母报告字母的位置，单独的 `/` 报告 `/` 的位置，未闭合的字符串报告开引号的位置。例如 `12ab` 在位置 2 报错，`a / b` 在位置 2 报错，`x "a\` 在位置 2 报错，因为反斜杠转义了一个不存在的字节，字符串没有闭合。测试 `Ch11.Errors` 检查这些位置。

## 11.3 逐字节状态机

参考实现是一个有七个状态的状态机。前六个对应 Normal、Identifier、Integer、String、StringEscape、LineComment。第七个 `slash` 表示刚读到一个 `/`。

Normal 遇到 `/` 时必须看下一个字节才能决定它是注释的开头还是错误。一次性处理整个输入的代码可以直接读 `input[i + 1]`。我们把"看下一个字节"写成一个状态，使每个字节恰好经过一次 `step`。当输入分成多个 chunk 时，`/` 可能是一个 chunk 的最后一个字节，这时下一个字节还不存在，状态是唯一能把这个信息带到下一次调用的地方（11.6 节）。StringEscape 出于同样的原因也是一个独立状态。

下表列出七个状态的全部转移，`step` 是它的直接翻译。最后一列标出"自环且无输出"的行，即读到该字节后留在原状态、不写 token。11.5 节的快进只跳过这类行描述的字节。

| 状态 | 读到的字节 | 下一状态 | 输出 | 自环且无输出 |
|---|---|---|---|---|
| Normal | 空白 | Normal | | 是 |
| Normal | `(` `)` `,` `;` | Normal | symbol | |
| Normal | `[A-Za-z_]` / `[0-9]` / `"` / `/` | Identifier / Integer / String / `slash` | 记下起点 | |
| Normal | 其他 | 错误 | | |
| Identifier | `[A-Za-z0-9_]` | Identifier | | 是 |
| Identifier | 其他 | 按 Normal 处理这个字节 | 先输出 identifier | |
| Integer | `[0-9]` | Integer | | 是 |
| Integer | `[A-Za-z_]` | 错误 | | |
| Integer | 其他 | 按 Normal 处理这个字节 | 先输出 integer | |
| String | 除 `"` 与 `\` 以外 | String | | 是 |
| String | `\` | StringEscape | | |
| String | `"` | Normal | string | |
| StringEscape | 任意 | String | | |
| LineComment | 除 LF 以外 | LineComment | | 是 |
| LineComment | LF | Normal | | |
| `slash` | `/` | LineComment | | |
| `slash` | 其他 | 错误（位置是 `/`） | | |

标"是"的五行中，`tokenize_fast` 只为 Identifier、String、LineComment 三行写了跳跃函数。Normal 的空白与 Integer 的数字为什么不快进，见 11.5 节末尾。

```cpp file=kernels.hpp
inline State step(State s, std::uint8_t x, std::size_t pos, std::size_t &start,
                  std::vector<Token> &out) {
  switch (s) {
  case State::normal:
    return detail::start_token(x, pos, start, out);
  case State::identifier:
    if (ident_continue_table[x]) {
      return s;
    }
    // x 结束标识符，它本身还要在 Normal 状态下处理一次。
    out.push_back({Kind::identifier, start, pos - start});
    return detail::start_token(x, pos, start, out);
  case State::integer:
    if (is_digit(x)) {
      return s;
    }
    if (is_ident_start(x)) {
      throw LexError("整数后紧跟字母", pos);
    }
    out.push_back({Kind::integer, start, pos - start});
    return detail::start_token(x, pos, start, out);
  case State::string:
    if (x == '"') {
      out.push_back({Kind::string, start, pos + 1 - start});
      return State::normal;
    }
    return x == '\\' ? State::string_escape : s;
  case State::string_escape: // 被转义的字节不解释
    return State::string;
  case State::line_comment:
    return x == '\n' ? State::normal : s;
  case State::slash:
    if (x != '/') {
      throw LexError("单独的 /", start);
    }
    return State::line_comment;
  }
  return s; // 不可达：switch 覆盖了全部状态
}
```

`step` 读入当前状态 `s`、字节 `x` 及其绝对位置 `pos`，返回新状态。Normal 状态的处理在 `detail::start_token` 中：空白不改变状态，符号直接输出一个长度为 1 的 token，标识符、整数、字符串和 `/` 的首字节把 `start` 设为 `pos` 并进入对应状态，其余字节抛出错误。Identifier 与 Integer 遇到不属于自己的字节时先输出 token，再把这个字节交给 `start_token`，因为它可能是下一个 token 的开头，例如 `x1,` 中的逗号。String 遇到引号时输出包含两端引号的 token，遇到反斜杠时进入 StringEscape，下一个字节无论是什么都回到 String。

```cpp file=lexer.cpp
std::vector<Token> tokenize_scalar(Bytes input) {
  std::vector<Token> out;
  State s = State::normal;
  std::size_t start = 0;
  for (std::size_t i = 0; i < input.size(); ++i) {
    s = step(s, input[i], i, start, out);
  }
  finish_state(s, start, input.size(), out);
  return out;
}
```

循环对每个字节调用一次 `step`，结束后由 `finish_state` 处理 EOF：Identifier 与 Integer 输出最后一个 token，LineComment 与 Normal 正常结束，String、StringEscape 与 `slash` 抛出错误。

以输入 `f(x1, "a\"b") // c` 加一个 LF 为例，共 19 个字节，位置 0..18。位置 0 的 `f` 进入 Identifier。位置 1 的 `(` 结束标识符，输出 `identifier@0+1`，再作为符号输出 `symbol@1+1`。位置 2、3 的 `x1` 是标识符，位置 4 的逗号输出 `identifier@2+2` 与 `symbol@4+1`。位置 6 的引号进入 String，位置 8 的反斜杠进入 StringEscape，位置 9 的引号被转义，位置 11 的引号输出 `string@6+6`。位置 12 输出 `symbol@12+1`。位置 14、15 的 `//` 经过 `slash` 进入 LineComment，位置 18 的 LF 回到 Normal。结果是 6 个 token，测试 `Ch11.HandExamples` 检查这个例子。

Identifier 状态用 `ident_continue_table[x]` 判断字节是否属于 `[A-Za-z0-9_]`。这张 256 项的表在编译期由 `is_ident_continue` 生成，是标量 lexer 的常见写法。我们不直接调用 `is_ident_continue`，因为它由三个短路条件组成，而标识符中字母、数字与下划线随机混合，三个条件中哪一个成立无法预测。在 11.7 节的 `long_ident` 输入上，直接调用的写法约 373 µs，每次运行约 35000 次分支误预测。查表写法约 38 µs，约 370 次。参考实现若保留前一种写法，11.7 节的加速比会被放大约 10 倍。

## 11.4 跳跃函数

三个跳跃函数共用一个契约，只有事件集合不同。

```cpp file=kernels.hpp
// 要求 from <= input.size()。返回 [from, input.size()) 中第一个事件字节的位置，
// 没有事件时返回 input.size()。只读 input 范围内的字节；from == input.size() 时不读内存。
//   skip_ident   事件：不属于 [A-Za-z0-9_] 的字节
//   skip_string  事件：引号或反斜杠
//   skip_line    事件：LF
using SkipFn = std::size_t(Bytes input, std::size_t from);
```

返回值与第 2 章的 `find_first_of` 一样，找不到时等于 `input.size()`。参数 `from` 让调用者不必为每次调用构造子 span，返回的位置也直接是绝对位置。例如 `skip_string` 在 `ab"c` 上从 0 开始返回 2，`skip_ident` 在 `abc_9+1` 上从 1 开始返回 5。

### String 与 LineComment：相等比较

`skip_string` 的事件集合只有两个字节，与第 2 章的 `find_first_of` 同形，只是 needle 固定。

```cpp file=x86.cpp
  std::size_t i = from;
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(input.data() + i);
    const std::uint64_t m = _cvtmask64_u64(
        _kor_mask64(_mm512_cmpeq_epi8_mask(x, quote), _mm512_cmpeq_epi8_mask(x, backslash)));
    if (m != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(m));
    }
  }
  return skip_string_scalar(input, i);
```

每块 64 字节比较两次。`_mm512_cmpeq_epi8_mask` 逐字节比较，相等的字节在 64 位 mask 中对应位置 1，第 k 个字节对应 bit k。`_kor_mask64` 对两个 mask 寄存器按位或，`_cvtmask64_u64` 把结果搬到通用寄存器。非零时最低置位就是块内第一个事件。

以块的前 8 个字节 `a"b\c"de` 为例，按字节位置从左到右写出 mask 的 bit 0..7：

```text
位置          0 1 2 3 4 5 6 7
字节          a " b \ c " d e
cmpeq 引号    0 1 0 0 0 1 0 0
cmpeq 反斜杠  0 0 0 1 0 0 0 0
kor           0 1 0 1 0 1 0 0
```

合并后的 mask 最低置位是 bit 1，`countr_zero` 返回 1，即位置 1 的引号。换成跨块的例子：从 0 开始、引号位于位置 70 时，第一块的 mask 为 0，第二块的 mask 是 `1 << 6`，返回 64 + 6 = 70。测试 `Ch11.SkipHandExamples` 检查这两个例子。

不足 64 字节的尾部交给 `skip_string_scalar`，它从 `i` 开始逐字节检查，返回的已经是绝对位置。`n - i >= 64` 保证整块 load 不越过 `input.size()`，`from == n` 时循环一次也不执行，也不读内存。`skip_line_avx512` 只比较一次 LF，其余相同。

NEON 版每块 16 字节，事件位置的提取与第 2 章的 `find_first_of_neon` 相同，我们把它写成一个小函数供三个跳跃函数共用。

```cpp file=neon.cpp
// ev 的每个 lane 是 0xFF（事件）或 0x00。块中没有事件时返回 16，否则返回首个事件的 lane。
std::size_t first_event(uint8x16_t ev) {
  if (vmaxvq_u8(ev) == 0) {
    return 16;
  }
  return static_cast<std::size_t>(std::countr_zero(ch02::nibble_mask(ev))) / 4;
}
```

`vmaxvq_u8` 先判断块中有没有事件，有事件时 `ch02::nibble_mask` 把每个 lane 压成 4 位，最低置位除以 4 就是 lane 号。例如只有 lane 3 是事件时，`nibble_mask` 得 `0xF000`，`countr_zero` 得 12，返回 3。

```cpp file=neon.cpp
  for (; n - i >= 16; i += 16) {
    const uint8x16_t x = vld1q_u8(input.data() + i);
    const std::size_t k = first_event(vorrq_u8(vceqq_u8(x, quote), vceqq_u8(x, backslash)));
    if (k != 16) {
      return i + k;
    }
  }
  return skip_string_scalar(input, i);
```

两次 `vceqq_u8` 的结果用 `vorrq_u8` 合并后交给 `first_event`，结构与 AVX-512 版逐行对应。

### Identifier：nibble 查表

Identifier 的事件是 `[A-Za-z0-9_]` 的补集。我们有两种写法可选。范围比较写法沿用第 1 章的平移技巧：`(x | 0x20) - 'a' <= 25` 判断字母，`x - '0' <= 9` 判断数字，再比较一次 `'_'`，最后合并三个结果。查表写法沿用第 4 章：把集合分解成 16×16 网格上的矩形，两次查表得到行标签和列标签。

我们选用查表，理由有两条。(i) 第 4 章的 `make_tables` 与 `tables_match` 可以在编译期穷举 256 个字节，证明表与 `is_ident_continue` 一致，范围比较的三个技巧则要逐个验证。(ii) 查表的指令数与集合形状无关。按源码计数，AVX-512 上查表每块是 2 次 AND、1 次移位、2 次 `vpshufb` 与 1 次 `vptestnmb`，范围比较是 1 次 OR、2 次减法、3 次比较与 2 次 mask 合并。NEON 上查表是 AND、移位、2 次 `tbl`、`tst` 与取反共 6 条，范围比较是 8 条再加取反。两种写法的速度我们没有单独测量，对本集合，两者的差别只有几条指令。

```cpp file=kernels.hpp
inline constexpr std::array<ch04::Rect, 4> ident_rects{{
    {ch04::nibble_set({3}), nibble_range(0x0, 0x9), 0x01},
    {ch04::nibble_set({4, 6}), nibble_range(0x1, 0xF), 0x02},
    {ch04::nibble_set({5, 7}), nibble_range(0x0, 0xA), 0x04},
    {ch04::nibble_set({5}), ch04::nibble_set({0xF}), 0x08},
}};
inline constexpr ch04::NibbleTables ident_tables = ch04::make_tables(ident_rects);
static_assert(ident_tables.lo == std::array<std::uint8_t, 16>{5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 2,
                                                              2, 2, 2, 10});
static_assert(ident_tables.hi ==
              std::array<std::uint8_t, 16>{0, 0, 0, 1, 2, 12, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0});
static_assert(ch04::tables_match(ident_tables, is_ident_continue));
```

四个矩形分别是：行 3 列 0..9（数字），行 {4, 6} 列 1..F（`A..O` 与 `a..o`），行 {5, 7} 列 0..A（`P..Z` 与 `p..z`），行 5 列 F（`_`）。`nibble_range(first, last)` 构造列集合 `{first, ..., last}`。四个矩形各占一个标签位，用掉 8 位预算中的 4 位。第三个 `static_assert` 让编译器穷举 256 个字节。

查表的读法与第 4 章相同。字节 x 的高 nibble `x >> 4` 是行号，低 nibble `x & 0xF` 是列号。`lo[c]` 记录哪些矩形包含列 c，`hi[r]` 记录哪些矩形包含行 r，每个矩形一位。`lo[x & 0xF] & hi[x >> 4]` 非零，当且仅当某个矩形同时包含 x 的行与列，即 x 在类中。

手算三个字节。`_` = `0x5F`，`lo[0xF] = 10 = 0b1010`，`hi[5] = 12 = 0b1100`，相与得 8，在类中。`Z` = `0x5A`，`lo[0xA] = 6`，`hi[5] = 12`，相与得 4，在类中。`@` = `0x40`，`lo[0] = 5`，`hi[4] = 2`，相与得 0，不在类中。`@` 与 `A` 同在行 4，第二个矩形的列集合从 1 开始，所以排除了列 0。测试 `Ch11.IdentTableExamples` 检查这三个结果。

```cpp file=x86.cpp
    const __m512i x = _mm512_loadu_si512(input.data() + i);
    const __m512i lo = _mm512_and_si512(x, nibble);
    const __m512i hi = _mm512_and_si512(_mm512_srli_epi16(x, 4), nibble);
    // vptestnmb：行标签与列标签不相交的 lane 置 1，即不属于 [A-Za-z0-9_] 的字节。
    const std::uint64_t m = _cvtmask64_u64(_mm512_testn_epi8_mask(
        _mm512_shuffle_epi8(lo_table, lo), _mm512_shuffle_epi8(hi_table, hi)));
```

`_mm512_shuffle_epi8`（`vpshufb`）以每个字节的低 4 位为下标，在表的同一 128 位子块内取一个字节，下标字节的最高位为 1 时结果为 0。16 项表广播到四个子块，下标都已与 `0x0F` 相与，所以它在这里就是逐字节查表。高 nibble 用 `_mm512_srli_epi16` 取出：AVX-512 没有 8 位移位，只能按 16 位 lane 右移 4 位，这时高字节的低 4 位会移进低字节的高 4 位，再与 `0x0F` 相与清掉。例如 16 位 lane 中低字节 `0x5F`、高字节 `0x41`，即 `0x415F`，右移得 `0x0415`，低字节 `0x15 & 0x0F = 0x5`，高字节 `0x04 & 0x0F = 0x4`，正好是两个字节各自的高 nibble。

这段代码与第 4 章的 `structural64_avx512` 只差最后一条指令。第 4 章要的是类中的字节，用 `_mm512_test_epi8_mask`。这里要的是类外的字节，`_mm512_testn_epi8_mask`（`vptestnmb`）在 `(a & b) == 0` 时置 1，直接给出事件 mask，不需要再取反。例如块的前 6 个字节是 `abc_9+`，位置 5 的 `+` = `0x2B` 的行 2 没有任何标签，mask 的最低置位是 bit 5。

```cpp file=neon.cpp
    const uint8x16_t in_class = vtstq_u8(vqtbl1q_u8(lo_table, vandq_u8(x, vdupq_n_u8(0x0F))),
                                         vqtbl1q_u8(hi_table, vshrq_n_u8(x, 4)));
    // 事件是类外字节，所以取反。
    const std::size_t k = first_event(vmvnq_u8(in_class));
```

NEON 版的结构相同，有两处差别。(i) `vshrq_n_u8` 按 8 位 lane 移位，高 nibble 不需要再与 `0x0F` 相与。`vqtbl1q_u8` 在下标不小于 16 时返回 0，这里的下标都小于 16。(ii) NEON 没有"相与为零"的测试指令，`vtstq_u8` 在 `(a & b) != 0` 的 lane 置 `0xFF`，给出类中字节，`vmvnq_u8` 逐位取反后得到事件向量。`first_event` 要求每个 lane 全 0 或全 1，取反保持这个形式。

## 11.5 同一个状态机加快进

`tokenize_fast` 不另写一个状态机。它在 Identifier、String、LineComment 三个状态下先调用跳跃函数，再把事件字节交给与 `tokenize_scalar` 相同的 `step`。

```cpp file=lexer.cpp
  for (std::size_t i = 0; i < n; ++i) {
    // 三个状态先快进到本状态的第一个事件。快进跳过的字节在 step 中都不改变状态。
    switch (s) {
    case State::identifier:
      i = skip.ident(input, i);
      break;
    case State::string:
      i = skip.string(input, i);
      break;
    case State::line_comment:
      i = skip.line(input, i);
      break;
    default:
      break;
    }
    if (i == n) {
      break;
    }
    // 事件字节与其他状态下的字节都交给同一个 step。
    s = step(s, input[i], i, start, out);
  }
  finish_state(s, start, n, out);
```

正确性来自一个可以逐个状态检查的不变量：跳跃函数跳过的每个字节，在 `step` 中都返回原状态且不写输出。Identifier 下的 `[A-Za-z0-9_]`、String 下的非引号非反斜杠字节、LineComment 下的非 LF 字节都满足这一点，它们正是 11.3 节转移表中这三个状态标"是"的行，也可以对照 `step` 的代码逐个确认。所以快进 k 个字节等价于对这 k 个字节调用 k 次 `step`。跳到末尾时退出循环，`finish_state` 看到的状态与 `tokenize_scalar` 相同，错误位置也相同。

仍以 11.3 节的 19 字节输入为例。位置 6 的引号进入 String 后，`skip.string` 从 7 跳到 8，`step` 处理反斜杠。StringEscape 不快进，`step` 处理位置 9。回到 String 后 `skip.string` 从 10 跳到 11，`step` 输出 `string@6+6`。这个字符串用了 2 次跳跃调用和 4 次 `step`，逐字节版用了 6 次 `step`。字符串越长，两者的差距越大。

跳跃函数通过 `Skippers` 中的三个函数指针传入。`skippers_impls()` 返回标量组和本机可用的原生组，测试对每一组都检查 `tokenize_fast` 与 `tokenize_scalar` 一致。标量组让我们单独验证"状态机加快进"这一改写，原生组再验证 SIMD kernel。`tokenize_fast(Bytes)` 使用列表的最后一项。

函数指针的代价是每次跳跃多一次间接调用，它属于 11.7 节讨论的每次调用固定开销。模板参数可以消除这次调用，但每次调用仍要准备常量并读一整块，所以我们保留更简单的函数指针。

Integer 与 Normal 不快进。整数通常只有几位，Normal 状态下的空白区间在本章的输入中也很短。如果某种输入有大段缩进，可以按同样的方式为 Normal 加一个跳过空白的函数，不变量的检查方法不变。

### 先一次处理一个事件

下面的伪代码是 String 状态下的跳跃循环，它只表达结构，不对应某个源文件。

```
// 伪代码：当前状态为 String
while 输入未结束:
    m = 本块中 (引号 或 反斜杠) 的位置
    if m == 0:
        前进一整块
    else:
        i = m 的最低置位
        跳过 i 之前的普通前缀
        用标量状态逻辑处理恰好一个事件
```

`string_end_one` 是这个循环的具体版本。它从开引号之后开始，返回闭引号的位置，未闭合时返回 `input.size()`。

```cpp file=lexer.cpp
  while (true) {
    i = skip(input, i); // 普通前缀一次跳过
    if (i == n || input[i] == '"') {
      return i;
    }
    // 事件是反斜杠：它和被转义的字节一起消费。被转义的字节越过末尾时字符串未闭合。
    if (n - i <= 1) {
      return n;
    }
    i += 2;
  }
```

每轮调用一次跳跃函数，然后处理恰好一个事件。引号结束字符串，反斜杠连同下一个字节一起被消费。例如内容 `a\"b"` 从 0 开始：第一轮跳到位置 1 的反斜杠，`i` 变为 3。第二轮跳到位置 4 的引号，返回 4。

我们按这个顺序开发：先让"每次只处理一个事件"的版本通过全部测试，再考虑一次消费一个块内的多个事件。前者已经能验证"跳过普通区间"这个想法是否有效，后者要改变块内的循环结构，还要在块之间传递"上一块最后一个字节是未配对的反斜杠"。两步分开做，测量结果出现变化时，我们知道是哪一步的改写造成的。练习 `multi_event` 实现第二步。

## 11.6 跨 chunk 的状态

网络和文件读取常把输入分成若干 chunk 交给 lexer。流式 lexer 的接口是 `feed(chunk)` 加最后一次 `finish()`，所有 chunk 拼接后的输出必须与一次性处理相同。为此，一次 `feed` 结束时要保存的状态包括以下几项。

(i) 当前状态。它已经包含了两种"悬而未决"的情形：`slash` 表示块末是一个待定的 `/`，`string_escape` 表示块末是字符串中的反斜杠，下一块的首字节要按转义处理。

(ii) 当前 token 的绝对起点。标识符或字符串可能跨越很多个 chunk，结束时要输出它的起点与长度。因为 `Token` 不复制内容，长度由结束位置减起点得到，不需要缓存 token 的文本。如果 lexer 要复制 token 内容，还要保存已累计的部分文本，因为调用者可能在 `feed` 返回后就丢弃这个 chunk，之后无法再按偏移回读。

(iii) 已喂入的字节数，即下一个 chunk 首字节的绝对位置。token 的偏移和错误位置都是绝对位置。(iv) 已输出的 token。

`step` 接受绝对位置，所以流式 lexer 可以直接复用它：chunk 中第 i 个字节的位置是已喂入字节数加 i。EOF 语义由 `finish_state` 给出：未闭合的字符串报错，行注释正常结束，待定的 `/` 报错。练习 `streaming_lexer` 要求实现这个类，练习 `chunk_state` 讨论为什么只记住块末的一个字符不够。

## 11.7 测量：普通区间的长度

基准用四种长度均为 65536 字节的输入比较 `tokenize_scalar` 与 `tokenize_fast`（AVX-512 跳跃函数）。`long_ident` 由 150 到 249 字节的标识符组成，平均长度 200.9。`long_string` 由约 500 字节的字符串组成，内容中普通字节占 99.0%。`escape_string` 的结构相同，但普通字节只占 30.2%，其余是 `\"` 转义对。`short_tokens` 由 `f(a1,2);` 一类的短 token 组成，标识符平均长 1.25 字节。普通字节的比例由基准程序的 `ordinary` 计数器输出，标识符的平均长度与跳跃调用次数由我们另写的小程序按同一生成器统计。

下表是在本机测得的中位时间（µs）。条件：Intel Xeon Gold 5418Y（Sapphire Rapids），GCC 14.2，Release（`-O3`），Google Benchmark 每项重复 10 次取中位数，进程用 `taskset` 绑定在一个空闲的核上。测量时机器上有其他负载（load average 约 5 至 6，共 96 个逻辑 CPU），CPU 频率调节未关闭。65536 字节的输入超过 48 KiB 的 L1 数据缓存，能放进 L2。两次完整运行之间，各项中位数的差别在 1% 以内。

| 输入 | token 数 | 跳跃调用次数 | scalar | fast_avx512 | scalar / fast |
|---|---|---|---|---|---|
| long_ident | 644 | 322 | 37.7 | 6.31 | 5.97 |
| long_string | 260 | 465 | 41.0 | 6.99 | 5.87 |
| escape_string | 260 | 22789 | 190.8 | 230.0 | 0.83 |
| short_tokens | 53956 | 15416 | 234.1 | 281.7 | 0.83 |

跳跃调用次数按输入内容数出：Identifier 每个标识符调用一次，String 在开引号之后和每个转义之后各调用一次。从表中可以读出两点。

(i) 普通区间长时，`tokenize_fast` 约快 6 倍。`long_string` 平均每次跳跃调用覆盖约 140 字节，`long_ident` 约 200 字节，一次调用的固定开销分摊到三到四个 64 字节块上。

(ii) 普通区间短时，`tokenize_fast` 反而更慢，耗时约为标量的 1.2 倍。`short_tokens` 的两个版本输出同样的 53956 个 token，差别来自 15416 次 `skip_ident` 调用，平均每次多花 (281.7 - 234.1) / 15416 ≈ 3.1 ns。这些调用平均只跳过 0.25 个字节，省下的逐字节工作抵不上一次间接调用、两张表的广播和一次 64 字节比较。

下表用 `perf stat` 读出用户态的指令数、分支误预测数与周期数，用来解释这两点。测量程序是一个调用同一个库的小程序，每项连续调用 2000 次，减去只做准备工作的一次运行，再除以 2000，绑定的核与上表相同。

| 输入 | 版本 | 指令数（千） | 分支误预测 | 周期数（千） |
|---|---|---|---|---|
| long_string | scalar | 661 | 429 | 145 |
| long_string | fast | 39 | 2 | 20 |
| escape_string | scalar | 527 | 18677 | 569 |
| escape_string | fast | 901 | 158 | 645 |
| short_tokens | scalar | 1422 | 6054 | 1329 |
| short_tokens | fast | 1881 | 3282 | 1458 |

这张表要回答的问题是：字符串中普通字节的占比从 99% 降到 30% 时，优势为什么会消失。我们先用一个模型算出事件间隔。设内容中每个单位以概率 q 是一个 2 字节的转义对，否则是 1 个普通字节，则普通字节占比 f = (1 - q) / (1 + q)。f = 0.302 对应 q ≈ 0.536，相邻两个转义平均相隔 (1 + q) / q ≈ 2.9 字节，其中普通字节只有 (1 - q) / q ≈ 0.87 个。f = 0.99 时 q ≈ 0.005，平均相隔约 200 字节。

事件密集时两个版本的瓶颈不同。标量版每次运行约有 18700 次分支误预测，约为转义个数 22659 的 0.82 倍，转义的位置随机，String 与 StringEscape 之间的切换难以预测。`long_string` 只有约 430 次，这解释了 `escape_string` 的标量耗时为什么是 `long_string` 的约 4.7 倍。

`tokenize_fast` 把普通前缀的长度变成了 `countr_zero` 的结果，分支走向几乎固定，误预测只有约 160 次。代价是每个事件约 40 条指令（901 千除以 22789），总指令数是标量版的 1.7 倍。每个事件平均约 28 个周期（645 千除以 22789），我们推测原因是下一次跳跃的起点依赖上一次的结果，load、比较、mask 转移与 `tzcnt` 串成一条依赖链（第 8 章），这一点没有逐条验证。

事件越密集，回到状态机的次数越多，每次跳跃能省下的字节越少，跳跃调用的固定开销与事件处理成本占了主导。`short_tokens` 上 `tokenize_fast` 的误预测反而更少，多出的约 46 万条指令平均到每次 `skip_ident` 调用约 30 条，耗时的增加来自这些指令。

这组数字只说明 scanner。若后面接一个 parser，它对 `short_tokens` 的 53956 个 token 逐个工作，scanner 的变化对总时间的影响要按 parser 的耗时重新计算。

## 测试

`test.cpp` 中的测试分五类。

(i) 手算与错误。`HandExamples` 检查 `abc 42;` 与 11.3 节的例子。`Errors` 列出 12 种错误输入，例如未闭合的字符串、末尾的反斜杠、字符串外的非 ASCII、单独的 `/`、`12ab` 与 `0x1F`，以及错误发生在 64 字节之后的长输入，检查 `tokenize_scalar` 的错误位置，再检查每组跳跃函数下 `tokenize_fast` 的错误位置与消息完全相同。

(ii) 跳跃函数。`SkipHandExamples` 检查 11.1 与 11.4 节手算的位置，包括 `a"b\c"de` 的 mask 例子和 `"hello, world"` 在两种事件集合下的不同结果。`SkipFunctionsMatchScalar` 对三种跳跃函数，在 200 字节的普通字节缓冲中把事件依次放在 0、1、15、16、17、31、32、33、47、48、49、63、64、65、127、128、129、199，覆盖 NEON 的 16 字节块和 AVX-512 的 64 字节块的边界前后，并以每个位置作为起点与标量对照。另外把全部 256 个字节值分别放在第一块和第二块中，检查事件集合在每个字节值上的定义。`SkipGuardPage` 让输入末端紧贴不可访问页，长度取 0..129 以及 255、256、257、1000，起点取 0、n/2、n-1、n，任何越过 `input.size()` 的整块 load 都会触发 SIGSEGV。

(iii) 边界输入。`FastMatchesScalarOnSpecialInputs` 包括空输入、只有空白、空字符串 `""`、转义密集的 `"\\\"\\\""`、每个 token 只有一个字符的 `a(1,b;c)d"e"f`、在 EOF 结束且没有 LF 的注释、300 字节的标识符、500 字节的字符串、400 字节的注释，以及从开引号之后算起、反斜杠恰好是第一个 64 字节块的最后一个字节而被转义的引号位于下一块首字节的字符串。

(iv) 随机程序。`RandomPrograms` 用固定种子生成 300 个合法程序，生成器同时记下应有的 token，作为 `tokenize_scalar` 的独立参照。程序混合标识符、整数、符号、含任意字节和转义的字符串、含任意字节的注释与空白，前 200 个是短 token，后 100 个含长达 300 字节的 token。`MutatedPrograms` 把 600 个随机程序各改坏一处（改写一个字节、截断或插入 `/` 与引号），要求两个 lexer 的结果或错误完全相同，并确认其中超过 150 个确实出错。

(v) `StringEndOne` 在反斜杠与引号密集的内容上，从每个起点对照 `string_end_one` 与 `string_end_scalar`。

```sh
./build/release/labs/11_scanner/ch11_test --gtest_filter='Ch11.*'
```

NEON 实现已在 qemu 下验证正确性。qemu 的运行时间不反映任何真实 CPU 的性能。

## 练习

#### 练习 `streaming_lexer`（推荐）

在 `kernels.hpp` 的 `class Lexer` 中加入跨 chunk 的状态，在 `exercises.cpp` 中实现 `feed` 与 `finish`。所有 chunk 拼接后的输出与错误必须与 `tokenize_scalar` 完全相同，错误位置是相对整个输入的绝对位置，错误可以在 `feed` 或 `finish` 中抛出。按 11.6 节的分析，`step` 与 `finish_state` 可以直接复用。逐字节版通过测试之后，再在 `feed` 中按 11.5 节的方式调用跳跃函数，注意跳跃函数的 `from` 与返回值是相对 chunk 的位置。

完成后 `Ch11Exercise.StreamingLexer` 会从 skipped 变为实际检查。它把每个输入随机切成 1..97 字节的 chunk，与一次性的 `tokenize_scalar` 对照，输入包括 11.2 节的错误情形和 EOF 情形：`"abc` 在 `finish` 时报未闭合，`x // c` 正常结束，`a /` 报待定的 `/`。另有几个短输入在每个切点切成两段，使待定的 `/`、块末的反斜杠、跨块的标识符和整数后的字母都恰好落在切点上。

#### 练习 `multi_event`（实践）

实现 `string_end_multi_avx512` 或 `string_end_multi_neon`，契约与 `string_end_one` 相同。每读一个 64 字节块，先得到引号与反斜杠的位图，再用第 2 章的 `ch02::emit_positions` 一次写出块内全部事件位置，然后在块内依次处理。NEON 版用四次比较加 `ch02::movemask64` 得到 64 位位图。

块内处理需要一个变量记住"下一个未被转义的位置"。反斜杠位于块的最后一个字节时，它转义的是下一块的第一个字节，这个变量必须带到下一块。完成后 `Ch11Exercise.MultiEvent` 在反斜杠密度不同的内容上从每个起点对照 `string_end_scalar`，并做保护页测试。最后在 `bench.cpp` 中加一项，用 `escape_string` 一类的内容比较 `string_end_multi` 与 `string_end_one`，说明一次提取全部位置在事件密集时省掉了什么，又多了什么。

#### 练习 `event_density`（思考）

11.7 节给出 f = (1 - q) / (1 + q)。(i) 推导这个式子，并推出相邻两个转义的平均间隔 (1 + q) / q。(ii) 对 f = 0.99、0.9、0.5、0.3，计算平均间隔和每次跳跃调用平均跳过的普通字节数。(iii) 设一次跳跃调用的固定开销相当于逐字节处理 c 个字节，写出 `tokenize_fast` 在 String 状态下比标量快的条件，并用 11.7 节 `short_tokens` 的 3.1 ns 与标量每字节约 2.9 ns（`escape_string` 的 190.8 µs 除以 65536）粗略估计 c。说明这个估计为什么只能当作数量级。

#### 练习 `chunk_state`（思考）

一种朴素的流式设计只记住上一块的最后一个字符。考虑上一块以 `\` 结尾的三种情形：`"ab\`、`// ab\`、`"ab\\`。写出每种情形下一块首字节的处理方式，说明为什么同一个最后字符对应不同的状态。再考虑上一块以 `2` 结尾、下一块以 `ab` 开头的情形，说明为什么还需要 token 起点与绝对偏移。最后列出本章语言的完整跨块状态，并说明如果语言加入嵌套块注释 `/* ... */`，状态要增加什么。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 广播常量 | `_mm512_set1_epi8` | `vdupq_n_u8` |
| 读 16 字节表 / 复制到子块 | `_mm_loadu_si128` + `_mm512_broadcast_i32x4` | `vld1q_u8` |
| 字节相等比较 | `_mm512_cmpeq_epi8_mask` | `vceqq_u8` |
| 合并比较结果 | `_kor_mask64` | `vorrq_u8` |
| 低 / 高 nibble | `_mm512_and_si512`、`_mm512_srli_epi16` | `vandq_u8`、`vshrq_n_u8` |
| 16 项查表 | `_mm512_shuffle_epi8` | `vqtbl1q_u8` |
| 类外字节 | `_mm512_testn_epi8_mask`（`vptestnmb`） | `vtstq_u8` + `vmvnq_u8` |
| 存在性测试 | mask 是否为 0 | `vmaxvq_u8` |
| 首个事件 | `_cvtmask64_u64` + `std::countr_zero` | `ch02::nibble_mask` + `std::countr_zero` / 4 |

与第 2、4 章相比，本章新出现的只有 `_mm512_testn_epi8_mask` 与 `vmvnq_u8`，其余都是已有 kernel 的组合。

## 延伸阅读

- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html)：查 `_mm512_testn_epi8_mask` 与 `_mm512_test_epi8_mask` 的定义，比较两者的结果位。
- [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：查 `vtstq_u8`、`vmvnq_u8` 与 `vmaxvq_u8` 的语义。
- Geoff Langdale, Daniel Lemire. [Parsing Gigabytes of JSON per Second](https://arxiv.org/abs/1902.08318). VLDB Journal, 2019：读 stage 1 与 stage 2 的划分，观察作者为什么先用 SIMD 找出全部结构位置，再让标量代码在这些位置上工作。第 12 章实现其中的字符串 mask。
- [simdjson](https://github.com/simdjson/simdjson)：上述论文的生产实现，`json_scanner` 与 `json_string_scanner` 处理跨 64 字节块的转义与引号状态，可与练习 `multi_event` 和 `chunk_state` 对照。
