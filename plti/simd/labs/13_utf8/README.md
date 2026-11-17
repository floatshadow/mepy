# 第 13 章 · UTF-8 验证

UTF-8 把一个 Unicode 字符写成 1 到 4 个字节。验证器回答一个布尔问题：给定的字节串能否完整地切分成合法的 UTF-8 字节序列。标量写法是逐字符的状态机，每读到一个首字节（lead byte），就决定后面还要几个字节、第二字节允许什么范围。下一个字符从哪里开始取决于当前字符的长度，这条依赖链让状态机无法逐字节并行。

本章把状态机改写成"每个位置只看它之前至多三个字节"的局部约束，再用 Keiser 与 Lemire 的 lookup 算法把这些约束压缩成三次 16 项查表和两次饱和减法。我们依次写出合法字节规则、标量参考、AVX-512BW 实现与 NEON 实现，讨论跨块状态、ASCII 快路径与尾部，最后比较"返回布尔"与"返回首个错误位置"两种契约。查表部分推广了第 4 章的两表分类。表从两张变成三张，标签描述的是相邻两个字节的组合。

先修：第 3 章（`vpshufb` 与 128 位子块），第 4 章（nibble 查表与标签位），第 6 章（跨块状态）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、首字节规则、三张 nibble 表与错误标签、`validate_impls()` |
| `scalar.cpp` | 首字节规则 `lead_rule` 与标量参考 `validate_scalar` |
| `x86.cpp` | AVX-512BW 实现 `validate_avx512` |
| `neon.cpp` | NEON 实现 `validate_neon` |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 规则边界、全部标量值、三张表的穷举检查与差分测试 |
| `bench.cpp` | 三种文本分布、两种长度下的吞吐量 |

```sh
cmake --build --preset release && ./build/release/labs/13_utf8/ch13_test
```

## 13.1 合法字节规则

Unicode 标量值（scalar value）是 U+0000..U+10FFFF 中除去代理项（surrogate）U+D800..U+DFFF 的码点（code point）。UTF-8 按码点大小选择长度，码点的二进制位依次填进下表的 `x` 位置。

| 长度 | 码点范围 | 字节模式 |
|---|---|---|
| 1 | U+0000..U+007F | `0xxxxxxx` |
| 2 | U+0080..U+07FF | `110xxxxx 10xxxxxx` |
| 3 | U+0800..U+FFFF | `1110xxxx 10xxxxxx 10xxxxxx` |
| 4 | U+10000..U+10FFFF | `11110xxx 10xxxxxx 10xxxxxx 10xxxxxx` |

以 `10` 开头的字节 80..BF 叫 continuation byte，其余非 ASCII 字节是首字节。字节模式本身允许三类非法序列：(i) 过长编码（overlong），即用多于必要的字节写一个码点，(ii) 写出代理项，(iii) 写出大于 U+10FFFF 的值。Unicode 标准第 3 章的表 3-7 排除这三类，把合法序列按首字节分成下面几行。

| 首字节 | 总长度 | 第二字节 | 原因 |
|---|---|---|---|
| 00..7F | 1 | 无 | ASCII |
| C2..DF | 2 | 80..BF | C0、C1 只能写出 U+0000..U+007F 的过长编码 |
| E0 | 3 | A0..BF | E0 80..9F 是 U+0000..U+07FF 的过长编码 |
| E1..EC、EE..EF | 3 | 80..BF | 常规三字节 |
| ED | 3 | 80..9F | ED A0..BF 写出代理项 U+D800..U+DFFF |
| F0 | 4 | 90..BF | F0 80..8F 是 U+0000..U+FFFF 的过长编码 |
| F1..F3 | 4 | 80..BF | 常规四字节 |
| F4 | 4 | 80..8F | F4 90..BF 超过 U+10FFFF |

第三、第四字节总是 80..BF。表外的字节有两类：80..BF 不能开始一个字符，C0、C1、F5..FF 在合法 UTF-8 中从不出现。输入在多字节序列中途结束（EOF 截断）同样非法。

从表中可以看出，三类非法序列都只靠第二字节的范围排除。原因是第二字节携带了码点中紧接首字节的那几位。例如 `E0 9F BF` 解码为 `0x1F << 6 | 0x3F = 0x7FF`，它能用两字节 `DF BF` 写出，所以是过长编码。`ED A0 80` 解码为 `0xD << 12 | 0x20 << 6 = 0xD800`，是第一个代理项。`F4 90 80 80` 解码为 `4 << 18 | 0x10 << 12 = 0x110000`，比上界多 1。

`lead_rule` 把这张表逐行写成代码，后面的标量参考和练习都用它。

```cpp file=scalar.cpp
LeadRule lead_rule(std::uint8_t b) {
  if (b < 0x80) {
    return {1, 0, 0}; // ASCII
  }
  if (b < 0xC2) {
    return {0, 0, 0}; // 80..BF 是 continuation；C0、C1 只能写出过长编码
  }
  if (b < 0xE0) {
    return {2, 0x80, 0xBF};
  }
  if (b == 0xE0) {
    return {3, 0xA0, 0xBF}; // E0 80..9F 是 U+0000..U+07FF 的过长编码
  }
  if (b == 0xED) {
    return {3, 0x80, 0x9F}; // ED A0..BF 是代理项 U+D800..U+DFFF
  }
```

函数按字节值从小到大检查。`length` 为 0 表示 `b` 不能开始一个字符，`lo..hi` 是第二字节的范围。余下的五个分支依次处理 E1..EF（ED 已在前面单独处理）、F0、F1..F3、F4 与 F5..FF，此处从略。

## 13.2 标量参考

标量参考直接执行表 3-7：读首字节，查规则，检查后续字节，跳到下一个字符。

```cpp file=scalar.cpp
bool validate_scalar(Bytes in) {
  const std::size_t n = in.size();
  std::size_t i = 0;
  while (i < n) {
    const LeadRule r = lead_rule(in[i]);
    if (r.length == 0 || n - i < r.length) {
      return false; // 非法首字节，或 EOF 截断
    }
    if (r.length >= 2 && (in[i + 1] < r.lo || in[i + 1] > r.hi)) {
      return false;
    }
    for (unsigned k = 2; k < r.length; ++k) {
      if ((in[i + k] & 0xC0) != 0x80) {
        return false;
      }
    }
    i += r.length;
  }
  return true;
}
```

循环变量 `i` 总是指向一个字符的首字节。`n - i < r.length` 在读后续字节之前排除 EOF 截断，所以循环不会越界读。第二字节与表中范围比较，第三、第四字节只检查最高两位是否为 `10`。

以 `61 E4 B8 AD` 为例，`61` 是 ASCII，`i` 变为 1。`E4` 的规则是长度 3、第二字节 80..BF，`B8` 在范围内，`AD` 是 continuation，三字节解码为 U+4E2D（"中"），`i` 变为 4，返回 true。去掉末尾的 `AD`，在 `i = 1` 处 `n - i = 2 < 3`，返回 false。`E0 80 80` 在第二字节处失败，因为 `80 < A0`。

`i += r.length` 是一条循环携带依赖。不读完当前首字节，就不知道下一个字符从哪里开始。SIMD 版本要换一种不依赖切分位置的表述。

## 13.3 从状态机到位置约束

本节把"能否切分"改写成对每个位置独立成立的条件。我们定义三个逐位置的谓词：C[i] 表示 `in[i]` 是 continuation，M2[i]、M3[i]、M4[i] 分别表示 `in[i]` 是长度至少为 2、至少为 3、等于 4 的首字节。位置 i 期望是 continuation，当且仅当

```
E[i] = M2[i-1] 或 M3[i-2] 或 M4[i-3]
```

这是伪代码，输入之前的位置按 ASCII 处理。三项分别说：上一位置是任意多字节首字节，前两位置是三或四字节首字节，前三位置是四字节首字节。

在不出现非法首字节的前提下，输入能被正确切分，当且仅当每个位置都有 C[i] = E[i]，并且输入不以未完成序列结尾。正向成立是因为长度为 k 的首字节之后恰好跟 k - 1 个 continuation。反向用归纳：若 i 处是长度 k 的首字节，E 迫使 i+1..i+k-1 都是 continuation，而 i+k 处的三项都为假，所以 i+k 处不是 continuation，下一个字符从那里开始。对 E 与 C 逐位置异或，结果为 1 的位置就是缺少或多余 continuation 的位置。

下表对合法输入 `41 E4 B8 AD F0 9F 98 80`（"A中😀"）逐位置写出各谓词，1 表示成立。

| 位置 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| 字节 | 41 | E4 | B8 | AD | F0 | 9F | 98 | 80 |
| C | 0 | 0 | 1 | 1 | 0 | 1 | 1 | 1 |
| M2 | 0 | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| M3 | 0 | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| M4 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| E | 0 | 0 | 1 | 1 | 0 | 1 | 1 | 1 |

E 的每个 1 都能追溯到一个首字节。位置 2 由 M2[1] 置位，位置 3 由 M3[1] 置位，即位置 1 的 `E4` 是三字节首字节，它之后第 2 个位置必须是 continuation。位置 5、6、7 分别由位置 4 的 `F0` 通过 M2[4]、M3[4]、M4[4] 置位。C 与 E 处处相同，输入合法。

把"中"的第三字节换成 ASCII，再在后面接一个 continuation，得到非法输入 `E4 B8 41 80`。

| 位置 | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 字节 | E4 | B8 | 41 | 80 |
| C | 0 | 1 | 0 | 1 |
| E | 0 | 1 | 1 | 0 |
| C 异或 E | 0 | 0 | 1 | 1 |

位置 2 由 M3[0] 要求 continuation，实际是 `41`，缺少一个 continuation。位置 3 是 continuation，但它之前三个位置中没有足够长的首字节，多出一个 continuation。13.5 节用同一个输入展示向量算法如何在这两个位置报错。

只数 continuation 不足以验证。`E0 80 80` 的 C 是 `[0, 1, 1]`，E 也是 `[0, 1, 1]`，它通过了上面的检查，却是 U+0000 的过长编码。所以还要两类检查：(i) 非法首字节 C0、C1、F5..FF，(ii) E0、ED、F0、F4 对第二字节的特殊范围。练习 `overlong` 请你对其他几个非法序列做同样的分析。

这些条件中每一个都只涉及位置 i 与它之前至多三个字节。跨块时，下一块只需要上一块的末 3 字节。下一节把三类检查合成一次查表。

## 13.4 三张 nibble 表

lookup 算法从一个观察出发。上一节的大部分条件只涉及相邻两个字节 `(prev1, cur)`，其中 `prev1 = in[i-1]`、`cur = in[i]`。非法首字节、第二字节范围、"首字节后缺 continuation"和"ASCII 后多 continuation"都属于这一类。第二字节范围的边界都落在 16 的倍数上（80、90、A0、C0），所以 `cur` 只需要看高 nibble。首字节的边界 C2、E1、ED、EE、F1、F4、F5 不是 16 的倍数，所以 `prev1` 的两个 nibble 都要看。三个坐标是 `prev1` 的高 nibble、`prev1` 的低 nibble、`cur` 的高 nibble，各 16 种取值。

第 4 章用"行集合 × 列集合"的矩形描述两表查表能接受的集合。这里多一个坐标，每个标签位对应一个长方体，即三个坐标各取一个 nibble 集合后的乘积。三张表在各自坐标上记录"哪些标签包含这个 nibble"，三次查表之与的某一位为 1，当且仅当三个坐标都落在该标签的长方体内。下表列出算法使用的 9 个标签。

| 标签 | 位 | `prev1` 高 | `prev1` 低 | `cur` 高 | 覆盖的字节对 |
|---|---|---|---|---|---|
| `TOO_SHORT` | 0 | C..F | 任意 | 0..7、C..F | 首字节后跟非 continuation |
| `TOO_LONG` | 1 | 0..7 | 任意 | 8..B | ASCII 后跟 continuation |
| `OVERLONG_3` | 2 | E | 0 | 8..9 | E0 80..9F |
| `TOO_LARGE` | 3 | F | 4..F | 9..B | F4..FF 后跟 90..BF |
| `SURROGATE` | 4 | E | D | A..B | ED A0..BF |
| `OVERLONG_2` | 5 | C | 0..1 | 8..B | C0、C1 后跟 continuation |
| `TOO_LARGE_1000` | 6 | F | 5..F | 8 | F5..FF 后跟 80..8F |
| `OVERLONG_4` | 6 | F | 0 | 8 | F0 80..8F |
| `TWO_CONTS` | 7 | 8..B | 任意 | 8..B | continuation 后跟 continuation |

每一行对应 13.1 节规则表中的一条约束。逐条读如下。

- `TOO_SHORT`：C0..FF 之后必须是 continuation。`cur` 是 ASCII 或另一个首字节时，前一个字符还没写完。它对应 13.3 节 E[i] 的第一项 M2[i-1]。
- `TOO_LONG`：ASCII 字符只有一个字节，其后不能是 continuation。
- `OVERLONG_2`：C0 与 C1 后跟 continuation 时解码值小于 0x80。C0、C1 后跟其他字节时由 `TOO_SHORT` 报错，所以这两个字节无论后面是什么都会出错。
- `OVERLONG_3` 与 `OVERLONG_4`：E0 的第二字节低于 A0、F0 的第二字节低于 90 时，码点能用更短的序列写出。
- `SURROGATE`：ED 的第二字节为 A0..BF 时，解码值落在 U+D800..U+DFFF。
- `TOO_LARGE`：F4 的第二字节为 90..BF 时解码值超过 U+10FFFF。F5..FF 本身已经超过上界，它的长方体顺带覆盖 F5..FF 后跟 90..BF。
- `TOO_LARGE_1000`：补上 F5..FF 后跟 80..8F 的情形。F4 80..8F 合法，所以这一块不能并进 `TOO_LARGE` 的长方体，否则会误报 U+100000..U+10FFFF。
- `TWO_CONTS`：两个 continuation 相邻，作为三、四字节序列的后半部分时合法，作为多余字节时非法。查表无法区分这两种情形，13.5 节再处理。

9 个标签只占 8 位，因为 `TOO_LARGE_1000` 与 `OVERLONG_4` 共用 bit 6。第 4 章的结论是共用标签会接受两个矩形之间的交叉点。这两个长方体的第一、第三坐标都是 {F} 与 {8}，只在 `prev1` 的低 nibble 上不同，它们的并 {F} × {0, 5..F} × {8} 本身就是一个长方体，没有多出交叉点。`TOO_SHORT`、`TOO_LONG` 与 `TWO_CONTS` 在低 nibble 上取"任意"，三者之或在 `kernels.hpp` 中记作 `CARRY`，填满低 nibble 表的每一项。

把上表按坐标展开，得到三张表的数值。某张表的第 v 项，是在该表对应的坐标列中包含 v 的标签之或。例如 `prev1` 高 nibble 一列中包含 E 的标签是 `TOO_SHORT`（C..F）、`OVERLONG_3` 与 `SURROGATE`，即位 0、2、4，所以 `kByte1High[E]` 是 `0x15`。

| 表 | 索引 0..7 | 8 | 9 | A | B | C | D | E | F |
|---|---|---|---|---|---|---|---|---|---|
| `kByte1High`（`prev1` 高） | 02 | 80 | 80 | 80 | 80 | 21 | 01 | 15 | 49 |
| `kByte1Low`（`prev1` 低） | E7 A3 83 83 8B CB CB CB | CB | CB | CB | CB | CB | DB | CB | CB |
| `kByte2High`（`cur` 高） | 01 | E6 | AE | BA | BA | 01 | 01 | 01 | 01 |

第二行的 0..7 列分别列出 8 项，另外两行这 8 项都相同。从表中可以看出，`kByte1Low` 的项 2、3 只含 `CARRY`（`0x83`），其余各项多出的位对应 C0/E0/F0（项 0）、C1（项 1）、F4（项 4）、F5..FF（项 5..F）与 ED（项 D）。

`special_cases` 是三次查表之与的标量模型，测试和下面的手算都用它。

```cpp file=kernels.hpp
constexpr std::uint8_t special_cases(std::uint8_t prev1, std::uint8_t cur) {
  return kByte1High[prev1 >> 4] & kByte1Low[prev1 & 0x0F] & kByte2High[cur >> 4];
}
```

一个字节对给出三个索引。以 `ED A0` 为例：

```
prev1 = ED = 1110 1101        cur = A0 = 1010 0000
             ~~~~ ~~~~                   ~~~~
             E    D                      A
             |    |                      |
    kByte1High[E] kByte1Low[D]     kByte2High[A]
         0x15   &   0xDB        &      0xBA       = 0x10
```

`cur` 的低 nibble 不参与查表。两个手算例子说明查表过程。`ED A0` 查得 `kByte1High[E] = 0x15`、`kByte1Low[D] = 0xDB`、`kByte2High[A] = 0xBA`。`0x15 & 0xDB = 0x11`，再与 `0xBA` 得到 `0x10`，即 `SURROGATE`。`E0 80` 查得 `0x15`、`kByte1Low[0] = 0xE7`、`kByte2High[8] = 0xE6`，`0x15 & 0xE7 = 0x05`，再与 `0xE6` 得到 `0x04`，即 `OVERLONG_3`。把 `E0 80` 换成合法的 `E0 A0`，最后一步变为 `0x05 & 0xBA = 0`。

手推表容易抄错一项。测试 `Ch13.SpecialCasesMatchRules` 对全部 65536 个字节对检查两件事：(i) 低 7 位非零当且仅当这一对违反 `lead_rule` 给出的规则或属于"ASCII 后跟 continuation"，(ii) bit 7 为 1 当且仅当两个字节都是 continuation。规则的来源是 `lead_rule`，与三张表互相独立。

## 13.5 第三、第四字节

查表只看相邻两个字节，无法知道 continuation 之前的 continuation 属于几字节的序列。13.3 节 E[i] 的后两项 M3[i-2] 与 M4[i-3] 要单独计算。lookup 算法用饱和（saturate）减法得到它们，不需要比较指令。无符号饱和减法 a ⊖ b 逐字节计算 max(a - b, 0)。差为负时结果取 0，不回绕。

```cpp file=x86.cpp
  // 饱和减法后只有 prev2 >= E0、prev3 >= F0 的字节最高位为 1：
  // 这些位置必须是三、四字节序列的第三或第四字节。
  const __m512i third = _mm512_subs_epu8(prev2, _mm512_set1_epi8(0xE0 - 0x80));
  const __m512i fourth = _mm512_subs_epu8(prev3, _mm512_set1_epi8(0xF0 - 0x80));
  const __m512i must23 =
      _mm512_and_si512(_mm512_or_si512(third, fourth), _mm512_set1_epi8(char(0x80)));
  // TWO_CONTS 在 bit 7。异或后 bit 7 为 1 表示"需要却没有"或"有却不需要"。
  return _mm512_xor_si512(special, must23);
```

`prev2 ⊖ 0x60` 的最高位为 1，当且仅当 `prev2 >= 0xE0`。例如 `E4 ⊖ 60 = 84`，`DF ⊖ 60 = 7F`。`prev3 ⊖ 0x70` 同理判断 `prev3 >= 0xF0`。两者之或取最高位得到 `must23`，它在"必须是第三或第四字节"的位置为 `0x80`。必须用饱和减法。回绕减法下 `41 - 60 = E1`，最高位为 1，ASCII 会被当成三字节首字节。`>= E0` 与 `>= F0` 也包括非法的 F5..FF，这些字节已由查表报错，多出的标记不影响结果。

`special` 的 bit 7 是 `TWO_CONTS`。两者异或后，bit 7 为 1 有两种情形。第一种是 `must23` 为 1 而 `TWO_CONTS` 为 0，即此处需要第三或第四字节，实际却不是"continuation 之后的 continuation"。第二种正好相反，两个 continuation 相邻，前面却没有足够长的首字节。

三个例子覆盖三种结果。`E4 B8 AD` 的位置 2：`special_cases(B8, AD) = 0x80 & 0xCB & 0xBA = 0x80`，`must23` 因 `prev2 = E4` 为 `0x80`，异或得 0。`C2 80 80` 的位置 2：`special` 同样为 `0x80`，`prev2 = C2` 给出 `C2 ⊖ 60 = 62`，`must23 = 0`，异或得 `0x80`，报告多余的 continuation。`E4 B8 41` 的位置 2：`special_cases(B8, 41) = 0x80 & 0xCB & 0x01 = 0`，`must23 = 0x80`，报告缺少第三字节。

`ED A0 80` 在位置 2 也走这条路径。`special_cases(A0, 80) = 0x80`，`prev2 = ED` 使 `must23 = 0x80`，异或为 0，所以这个序列只在位置 1 报一次 `SURROGATE`。至此 13.3 节的三类条件都有了着落。`TOO_SHORT`、`TOO_LONG` 与这一步的异或合起来检查 C = E，其余标签检查非法首字节与第二字节范围。

下表对 13.3 节的非法输入 `E4 B8 41 80` 逐位置计算，输入之前按 ASCII（0）处理。

| 位置 | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| `cur` | E4 | B8 | 41 | 80 |
| `prev1` | 00 | E4 | B8 | 41 |
| `prev2` | 00 | 00 | E4 | B8 |
| `special_cases(prev1, cur)` | 00 | 00 | 00 | 02 |
| `must23` | 00 | 00 | 80 | 00 |
| 错误 = `special ^ must23` | 00 | 00 | 80 | 02 |

位置 2 由 `must23` 报告缺少第三字节，位置 3 由 `TOO_LONG`（`0x02`，ASCII 后跟 continuation）报告多余的 continuation。两个非零位置正是 13.3 节表中 C 异或 E 为 1 的位置。`prev3` 在这四个位置都不是 F0..FF，表中省略。

## 13.6 AVX-512：构造前驱字节

查表需要三个向量 `prev1`、`prev2`、`prev3`，其中 `prevk` 的第 i 个字节是 `in[i-k]`。块内前 k 个字节的前驱来自上一块。我们用 `_mm512_alignr_epi8`（`vpalignr`）把当前块与上一块拼接后移位。与第 3 章的 `vpshufb` 一样，`vpalignr` 只在 128 位子块内工作。

`vpalignr` 对每个子块 j 把两个源的子块 j 拼成 32 字节再右移。子块 1 的第 0 个字节需要的是子块 0 的最后一个字节，它不在任何一个源的子块 1 中。所以先构造一个辅助向量 `shifted`，它的子块 j 是输入的子块 j - 1，子块 0 是上一块的子块 3。

```cpp file=x86.cpp
// 一块 64 字节的错误向量，非零字节表示违反了某条约束。prev_input 是上一块。
__attribute__((target("avx512f,avx512bw"))) inline __m512i block_errors(__m512i input,
                                                                       __m512i prev_input) {
  // 第 j 个 128 位子块换成输入的第 j - 1 个子块，第 0 个换成上一块的子块 3。
  const __m512i shifted = _mm512_alignr_epi64(input, prev_input, 6);
  // 每个子块内把 shifted 与 input 拼成 32 字节，右移 16 - k 字节得到 k 字节之前的值。
  const __m512i prev1 = _mm512_alignr_epi8(input, shifted, 15);
  const __m512i prev2 = _mm512_alignr_epi8(input, shifted, 14);
  const __m512i prev3 = _mm512_alignr_epi8(input, shifted, 13);
```

`_mm512_alignr_epi64(a, b, 6)`（`valignq`）把 `a:b` 拼成 16 个 64 位元素（`a` 在高位），右移 6 个元素后取低 8 个。结果是 `[b6, b7, a0, ..., a5]`，按 128 位子块看就是 `[prev 的子块 3, input 的子块 0, 1, 2]`。`valignq` 以 64 位元素为单位跨越整个寄存器，没有子块限制。随后 `_mm512_alignr_epi8(input, shifted, 16 - k)` 在每个子块内取 `shifted` 的末 k 个字节接上 `input` 的前 16 - k 个字节。

下图把上一块记作 P0..P3、当前块记作 I0..I3，每格是一个 16 字节子块。

```
子块               0          1          2          3
prev_input         P0         P1         P2         P3
input              I0         I1         I2         I3
shifted            P3         I0         I1         I2      valignq，跨子块
prev1 的子块 j  =  shifted 子块 j 的第 15 字节，接 input 子块 j 的第 0..14 字节   vpalignr，子块内
prev1 的子块 1  =  I0[15], I1[0], I1[1], ..., I1[14]  =  in[15], in[16], ..., in[30]
```

最后一行逐字节写出子块 1。每个位置都拿到它前一个字节，子块 0 与子块 1 之间的接缝 `I0[15]` 来自 `shifted`。

跟踪两个位置可以验证。块内位置 16 在子块 1 的偏移 0，`prev1` 取 `shifted` 子块 1 的第 15 个字节，即输入的第 15 个字节。位置 0 在子块 0，`prev1` 取上一块的第 63 个字节。三个 `prevk` 共用同一个 `shifted`，所以每块只多一条 `valignq`。

我们考虑过三种替代方案。AVX-512VBMI 的 `_mm512_permutex2var_epi8` 能一步从两个源选出任意字节，但需要 VBMI 和三个 64 字节索引常量。`_mm512_permutex2var_epi64` 能代替 `valignq`，但要一个索引向量，而 `valignq` 用立即数就够了。从内存在 `in + i - 1`、`- 2`、`- 3` 处做三次非对齐 load 最直接，代价是第一块会读到输入之前的字节，必须单独处理。最终方案只用 AVX-512F/BW，`kernels.hpp` 中用 `cpu::avx512bw()` 检测。

函数的其余部分是查表与 13.5 节的饱和减法。

```cpp file=x86.cpp
  // vpshufb 只看索引的低 4 位与最高位，所以 16 位移位后要清掉从相邻字节移入的位。
  const __m512i low4 = _mm512_set1_epi8(0x0F);
  const __m512i byte1_high = _mm512_shuffle_epi8(
      broadcast16(kByte1High), _mm512_and_si512(_mm512_srli_epi16(prev1, 4), low4));
  const __m512i byte1_low =
      _mm512_shuffle_epi8(broadcast16(kByte1Low), _mm512_and_si512(prev1, low4));
  const __m512i byte2_high = _mm512_shuffle_epi8(
      broadcast16(kByte2High), _mm512_and_si512(_mm512_srli_epi16(input, 4), low4));
  const __m512i special = _mm512_and_si512(_mm512_and_si512(byte1_high, byte1_low), byte2_high);
```

x86 没有逐字节移位，`_mm512_srli_epi16` 按 16 位右移 4 位，高字节的低 4 位会移进低字节的高 4 位，与 `0x0F` 相与把它们清掉。这一步也清掉了最高位，否则按第 3 章 `vpshufb` 的规则，最高位为 1 的索引会输出 0。`broadcast16` 把 16 字节的表复制到四个子块，所以 `vpshufb` 只在子块内查表正好够用。在本机 GCC 14.2 的输出中，三张表的广播被提到循环外。三路相与、`must23` 的或与、异或后并入 `error` 的或，分别被合并成一条 `vpternlogd`。

## 13.7 跨块状态、ASCII 快路径与尾部

`validate_avx512` 在块与块之间传递三项状态：(i) 上一块的输入向量 `prev`，只用到它的末 3 字节，(ii) `incomplete`，标记上一块末尾的未完成序列，(iii) `error`，各块错误向量的或。

```cpp file=x86.cpp
// 处理一块并更新三项跨块状态。
__attribute__((target("avx512f,avx512bw"))) inline void
step(__m512i input, __m512i &prev, __m512i &incomplete, __m512i &error) {
  if (_mm512_movepi8_mask(input) == 0) {
    // 全 ASCII 块不会产生新错误，但不能偿还上一块欠下的 continuation。
    error = _mm512_or_si512(error, incomplete);
    incomplete = _mm512_setzero_si512();
  } else {
    error = _mm512_or_si512(error, block_errors(input, prev));
    incomplete = _mm512_subs_epu8(input, _mm512_loadu_si512(kIncompleteMax64.data()));
  }
  prev = input;
}
```

`_mm512_movepi8_mask`（`vpmovb2m`）把 64 个字节的最高位收集进 `__mmask64`，结果为 0 就表示整块是 ASCII。这样的块不需要查表，这就是 ASCII 快路径。快路径必须检查进入块的状态。上一块如果以 `E4` 结尾，本块开头就欠两个 continuation，而 ASCII 不能偿还这个需求。若快路径只是跳过本块，输入 `63 × 'a', E4, 64 × 'a'` 会被判为合法。所以快路径把 `incomplete` 并进 `error`。

`incomplete` 只在非 ASCII 块之后需要计算。`kIncompleteMax64` 除末 3 个位置外都是 FF，末 3 个位置是 EF、DF、BF。`input ⊖ max` 非零，当且仅当倒数第三个字节 >= F0、倒数第二个 >= E0 或最后一个 >= C0，即块末尾的序列还没写完。例如块以 `E4 B8` 结尾时，倒数第二个字节给出 `E4 ⊖ DF = 05`。块以完整的 `E4 B8 AD` 结尾时，三个位置分别是 `E4 <= EF`、`B8 <= DF`、`AD <= BF`，结果为 0。下一块不是 ASCII 时不需要这个标记。它的前 3 个字节与 `prev` 一起查表，缺少的 continuation 由 `TOO_SHORT` 或 `must23` 报告。

错误向量只做或运算，所有块处理完后才检查一次。对布尔契约，合法输入每块省掉一个分支，非法输入则要处理完整个输入才返回。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) bool validate_avx512(Bytes in) {
  const std::size_t n = in.size();
  __m512i prev = _mm512_setzero_si512(); // 输入之前视为 ASCII
  __m512i incomplete = _mm512_setzero_si512();
  __m512i error = _mm512_setzero_si512();
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    step(_mm512_loadu_si512(in.data() + i), prev, incomplete, error);
  }
  if (i < n) {
    // 尾部复制到填零的局部块。0 是 ASCII，不制造错误。截断仍被发现，见正文 13.7 节。
    alignas(64) std::uint8_t tail[64] = {};
    std::memcpy(tail, in.data() + i, n - i);
    step(_mm512_load_si512(tail), prev, incomplete, error);
  }
  error = _mm512_or_si512(error, incomplete);
  return _mm512_test_epi8_mask(error, error) == 0;
}
```

`prev` 初始为 0，相当于输入前有三个 ASCII 字节。最后不足 64 字节的尾部被复制进填零的局部块，再走同一个 `step`。`memcpy` 只读 `n - i` 个字节，不越过输入末尾。循环结束后把最后一块的 `incomplete` 并进 `error`，再用 `_mm512_test_epi8_mask` 判断是否有非零字节。

填充需要两点论证。第一，0 是 ASCII，跟在 ASCII 或完整字符之后不触发任何标签，所以填充不制造错误。

第二，填充不会掩盖截断。若输入以未完成序列结束，第一个填充字节恰好落在需要 continuation 的位置。它紧跟首字节时，查表报 `TOO_SHORT`。它是第三或第四字节时，`must23` 为 `0x80` 而 `TWO_CONTS` 为 0，异或报错。尾部全是 ASCII 时，走快路径，由上一块的 `incomplete` 报错。`n` 是 64 的倍数时没有填充块，由循环后的 `error |= incomplete` 报错。

两个例子分别走 `TOO_SHORT` 与 `incomplete` 两条路径。`n = 65` 且最后一个字节是 `C2`，填充块是 `C2 00 ...`，位置 1 的 `TOO_SHORT` 报错。`n = 64` 且以 `C2` 结尾时，最后一块的 `incomplete` 在位置 63 非零。

我们不用标量处理尾部，因为标量循环要从字符边界开始，还要知道上一块欠下几个 continuation，这需要把向量状态翻译成 13.1 节的状态机状态。填零的局部块让尾部复用同一条路径，代价是每次调用多一次 64 字节的清零与复制。AVX-512 的 masked load 也能做到这一点，第 22 章比较这些尾部方案。

## 13.8 NEON

NEON 版本以 16 字节为一块，结构与 AVX-512 版本相同。差别在前驱字节的构造。

```cpp file=neon.cpp
uint8x16_t block_errors(uint8x16_t input, uint8x16_t prev_input) {
  // vextq_u8(a, b, m) 取 a:b 拼接中从字节 m 起的 16 字节，即 k = 16 - m 字节之前的值。
  const uint8x16_t prev1 = vextq_u8(prev_input, input, 15);
  const uint8x16_t prev2 = vextq_u8(prev_input, input, 14);
  const uint8x16_t prev3 = vextq_u8(prev_input, input, 13);

  // 右移 4 位后的高 nibble 已在 0..15，TBL 不会越界。
  const uint8x16_t byte1_high = vqtbl1q_u8(vld1q_u8(kByte1High.data()), vshrq_n_u8(prev1, 4));
  const uint8x16_t byte1_low =
      vqtbl1q_u8(vld1q_u8(kByte1Low.data()), vandq_u8(prev1, vdupq_n_u8(0x0F)));
  const uint8x16_t byte2_high = vqtbl1q_u8(vld1q_u8(kByte2High.data()), vshrq_n_u8(input, 4));
  const uint8x16_t special = vandq_u8(vandq_u8(byte1_high, byte1_low), byte2_high);
```

NEON 寄存器只有 16 字节，`vextq_u8(prev, cur, 16 - k)` 直接在整个寄存器上拼接，不需要 `valignq` 那一步。`vshrq_n_u8` 是逐字节移位，高 nibble 不需要再与 `0x0F`。`vqtbl1q_u8`（`TBL`）对大于等于 16 的索引输出 0，这里的索引都在 0..15，第 3 章的越界规则不起作用。ASCII 快路径用 `vmaxvq_u8(input) < 0x80` 判断，它是一次横向（horizontal）归约。最后一次检查用 `vmaxvq_u8(error) == 0`。

| | AVX-512BW | NEON |
|---|---|---|
| 每块 | 64 字节 | 16 字节 |
| 前驱字节 | `valignq` + 3 条 `vpalignr` | 3 条 `vextq_u8` |
| 高 nibble | 16 位移位 + 与 `0x0F` | `vshrq_n_u8` |
| 三次查表 | `vpshufb`，表广播到四个子块 | `vqtbl1q_u8` |
| ASCII 判断 | `vpmovb2m` 得到 mask | `vmaxvq_u8` 横向归约 |
| 尾部 | 64 字节填零局部块 | 16 字节填零局部块 |

表中前两行的差别都来自寄存器宽度。AVX-512 的 64 字节分成四个子块，NEON 一个寄存器就是一个子块。simdjson 与 simdutf 的 NEON 实现每次 load 4 个向量，64 字节只做一次 ASCII 判断，以摊薄横向归约。本章为了与契约逐行对应，保留 16 字节一块。NEON 版本已在 qemu 下验证正确性，本章不给出它的性能结论。

## 13.9 测量

`bench.cpp` 用三种恰好 n 字节的合法文本：全 ASCII，混合（每个字符以 1/2 概率取 ASCII 字母，否则取 U+4E00..U+9FFF 的汉字），全四字节字符。长度取 4096 与 2^20。下表是在本机 Intel Xeon Gold 5418Y（Sapphire Rapids）上，GCC 14.2 `-O3`，每组 10 次重复取中位数的每次调用耗时。测量时机器上有其他负载（load average 约 2.5 到 5，共 96 个硬件线程）。

| 输入 | n | `scalar` | `avx512` | 比值 |
|---|---|---|---|---|
| 全 ASCII | 4096 | 8.2 µs | 52 ns | 158 |
| 混合 | 4096 | 7.0 µs | 292 ns | 24 |
| 全四字节 | 4096 | 5.8 µs | 292 ns | 20 |
| 全 ASCII | 2^20 | 1.95 ms | 14 至 17 µs | 约 115 至 140 |
| 混合 | 2^20 | 4.35 ms | 75.5 µs | 58 |
| 全四字节 | 2^20 | 2.13 ms | 75.4 µs | 28 |

从表中可以读出三点。(i) `avx512` 在非 ASCII 输入上的耗时与分布无关，混合与全四字节都是 4096 字节 292 ns，因为每块执行同样的指令。(ii) ASCII 快路径在 4096 字节上比查表路径快约 5.6 倍（292 / 52）。2^20 字节的全 ASCII 输入在多次运行之间波动较大，表中给出范围。(iii) `scalar` 的耗时随字符数与分支预测变化。混合输入从 4096 字节到 2^20 字节，每字节耗时变为约 2.4 倍。`perf stat` 显示分支预测失败率从 0.12% 升到 3.86%。我们推测基准反复处理同一段 4096 字节，分支预测器记住了它的模式。标量参考没有为速度优化，比值只说明本章两种实现之间的差距。

## 13.10 两种错误契约与转码

本章的契约只返回 valid / invalid，这使 13.7 节可以把错误累积到最后统一检查。若契约要求返回首个错误的位置，就要先定义"第一个错误"指什么。候选至少有三种：出错字符的首字节，缺少 continuation 的位置，以及违反约束的那个字节。它们给出不同的答案。对 `E0 80 80`，第一种是 0，第三种是 1（第二字节越界）。对以 `41 E4 B8` 结尾的输入，第一种是首字节 `E4` 的位置，第二种是 EOF。两个采用不同定义的实现输出不同，无法直接比较正确性，所以契约必须写明定义。练习 `first_error` 采用第一种。

定位契约的工作量也不同。错误向量只说明某一块附近有错，块内哪个字节最先违反约束还要从向量中提取。更简单的做法是向量路径逐块检查，在第一个出错的块上退回到字符边界，用标量重新扫描。

把 UTF-8 转码成 UTF-16 需要识别每个字符的边界，拼接各字节的有效位，再按码点大小输出一个或两个 16 位码元。每个字符的输出数量决定后面字符的写入地址，所以转码同时用到本章的分类、`vpshufb` 重排、拓宽（widen）、第 5 章的 compress 与前缀计数。我们建议先把验证与转码分开实现，验证通过后再转码，两者融合之前便于定位错误。练习 `utf16_transcode` 是这个方向的延伸。

## 测试

`test.cpp` 中的差分测试遍历 `validate_impls()`，与 `validate_scalar` 或手写的期望值对照。

- `BoundaryCases`：13.1 节规则表每一行的第二字节边界，例如 `E0 9F BF` 非法、`E0 A0 80` 合法、`ED 9F BF` 合法、`ED A0 80` 非法、`F4 8F BF BF` 合法、`F4 90 80 80` 非法，以及 `C0 80`、`C1 BF`、`F5`、`FF`、多余 continuation、EOF 截断与 13.3、13.5 节的例子。每个用例放在 9 个偏移处，使它跨越第 16 与第 64 字节，并可选地后接一整块 ASCII。
- `AllScalarValues`：U+0000..U+10FFFF 中去掉代理项的 1112064 个标量值，各自编码后单独验证，再按码点顺序拼成约 16 KB 一段的缓冲区验证。
- `SpecialCasesMatchRules` 与 `LookupExamples`：13.4 节对三张表的穷举检查和手算例子。
- `ErrorVectorExample`：用 `special_cases` 与饱和减法的标量模型重算 13.5 节逐位置的错误表。
- `ByteClassProduct`：24 个代表字节（每条区间边界的两侧）的全部 331776 个四字节组合，分别放在跨越第 64 字节处和输入末尾。
- `MutationsMatchScalar`：随机合法文本上替换一个字节、删掉末尾字节、在任意位置插入 continuation。
- `ErrorsAtBlockBoundaries` 与 `IncompleteBeforeAsciiBlock`：错误与合法多字节字符落在第 15、16、17、63、64、65 等字节，以及上一块以未完成序列结束、下一块全 ASCII 的情形。
- `GuardPage`：长度 0 到 130 的输入贴在保护页之前，检查尾部复制不越界读。

单字符穷举只检查每个字符单独出现的情形，跨字符边界与跨块边界的错误要靠后几项覆盖。

```sh
./build/release/labs/13_utf8/ch13_test --gtest_filter='Ch13.*'
```

## 练习

#### 练习 `validate_streaming`（推荐）

在 `exercises.cpp` 中实现 `Utf8Stream::feed` 与 `Utf8Stream::finish`。输入被调用者分成任意多个 chunk 依次喂入，`finish()` 返回全部 chunk 拼接后是否合法。状态已在 `kernels.hpp` 中给出：`need` 是当前字符还欠几个 continuation，`lo..hi` 是下一字节的允许范围，`ok` 记录是否已出错。读到首字节时用 `lead_rule` 设置三者，读到 continuation 时检查范围并把范围恢复为 80..BF。先手算 `E4 | B8 | AD` 三个 chunk 各自之后的状态，再写代码。`Ch13Exercise.Streaming` 把输入随机切成 1 到 97 字节的 chunk，与整体验证的结果对照，也逐字节喂入每个边界用例。

#### 练习 `first_error`（实践）

实现 `first_error_scalar` 与本机的原生版本。契约见 `kernels.hpp`：输入合法时返回 `in.size()`，否则返回使 `in[0..p)` 合法的最大 p。先证明这个 p 就是标量状态机失败时所在字符的起点。原生版本把 13.6 节的 `block_errors` 复制进 `exercises.cpp`，逐块检查错误向量，不再累积。某块出错时，在块起点之前至多 3 个字节内找到当前字符的首字节，从那里调用 `first_error_scalar`。所有整块都没有错误时，对剩余部分做同样的标量扫描。请说明为什么从这个位置开始扫描得到的结果与从头扫描相同。`Ch13Exercise.FirstError` 用手算例子、逐字节修改的随机文本和错误位于块边界的长输入检查。

#### 练习 `overlong`（思考）

`E0 80 80` 的两个后续字节都是 continuation，为什么它仍然非法。对 `C0 80`、`E0 80 80`、`F0 80 80 80` 三个序列，写出它们按字节模式解码得到的码点，指出 13.1 节规则表的哪一行排除了它们，再说明 13.4 节的哪个标签在哪个位置报错。

#### 练习 `ascii_state`（思考）

一块全是 ASCII 时，为什么还必须检查进入这一块时的状态。13.7 节的例子把首字节放在块的最后一个字节。再构造两个长度为 128 的输入，未完成序列分别以 `F0 9F` 和 `F0 9F 98` 结尾，说明删掉 `step` 快路径中的 `error = _mm512_or_si512(error, incomplete)` 之后 `validate_avx512` 为什么会接受它们，以及 `kIncompleteMax64` 的哪一个位置原本会报错。最后说明为什么非 ASCII 块的路径不需要这一行。

#### 练习 `utf16_transcode`（延伸）

不需要提交代码。设计一个把已验证的 UTF-8 转成 UTF-16 的向量算法：每块先按 13.4 节的方式找出首字节，再用 shuffle 把每个字符的有效位拼进 16 位或 32 位 lane，按码点是否大于 U+FFFF 决定输出一个码元还是一对代理项码元，最后用第 5 章的 compress 去掉 continuation 位置。写出一块内的输出数量如何由前缀计数得到，以及这个数量为什么是循环携带依赖。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 跨子块的 64 位元素拼接 | `_mm512_alignr_epi64`（`valignq`） | |
| 拼接后截取（前驱字节） | `_mm512_alignr_epi8`（`vpalignr`，子块内） | `vextq_u8` |
| 16 项查表 | `_mm512_shuffle_epi8`（`vpshufb`）+ `_mm512_broadcast_i32x4` | `vqtbl1q_u8` |
| 取高 nibble | `_mm512_srli_epi16` + `_mm512_and_si512` | `vshrq_n_u8` |
| 无符号饱和减法 | `_mm512_subs_epu8` | `vqsubq_u8` |
| 按位与、或、异或 | `_mm512_and_si512`、`_mm512_or_si512`、`_mm512_xor_si512` | `vandq_u8`、`vorrq_u8`、`veorq_u8` |
| ASCII 判断 | `_mm512_movepi8_mask`（`vpmovb2m`） | `vmaxvq_u8` |
| 错误向量是否全零 | `_mm512_test_epi8_mask` | `vmaxvq_u8` |

## 延伸阅读

- [The Unicode Standard, Chapter 3](https://www.unicode.org/versions/Unicode15.0.0/ch03.pdf)：3.9 节的表 3-7（Well-Formed UTF-8 Byte Sequences）是 13.1 节规则表的来源。同一节还定义了遇到非法序列时"最大子部分"的替换规则，读它可以看到定位契约的另一种定义。
- [RFC 3629](https://www.rfc-editor.org/rfc/rfc3629)：UTF-8 的 IETF 定义。第 4 节给出与表 3-7 等价的 ABNF 语法。
- John Keiser, Daniel Lemire. [Validating UTF-8 In Less Than One Instruction Per Byte](https://arxiv.org/abs/2010.03090). Software: Practice and Experience, 2021：lookup 算法的原始论文。读它对三张表的推导，以及与逐字节区间判断方案的比较。
- [simdjson](https://github.com/simdjson/simdjson) 的 `src/generic/stage1/utf8_lookup4_algorithm.h` 与 [simdutf](https://github.com/simdutf/simdutf) 的 `src/generic/utf8_validation/utf8_lookup4_algorithm.h`：本章算法的生产实现。读它们如何把四个 16 字节向量合成 64 字节一块，以及 ASCII 快路径的写法。
- Daniel Lemire, Wojciech Muła. [Transcoding Billions of Unicode Characters per Second with SIMD Instructions](https://arxiv.org/abs/2109.10433). Software: Practice and Experience, 2022：UTF-8 与 UTF-16 之间的向量转码，练习 `utf16_transcode` 的参考。
- Markus Kuhn. [UTF-8 decoder capability and stress test](https://www.cl.cam.ac.uk/~mgk25/ucs/examples/UTF-8-test.txt)：一组手工整理的边界与非法序列，可用来补充本章的测试。
