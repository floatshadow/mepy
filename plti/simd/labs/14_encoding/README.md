# 第 14 章 · Hex 与 Base64

Hex 与 Base64 把二进制数据写成可打印字符，解码是它们的逆过程。解码器要同时完成三件事：(i) 判断每个字符是否属于字母表（alphabet），(ii) 把字符映射为它代表的几位二进制数，(iii) 把这些位拼成字节，并把字节排到正确的输出位置。本章先用 hex 走一遍这三步，再用同样的结构实现严格的 Base64 解码。

两种编码在 SIMD 中的难点不同。Hex 的每个字节由两个相邻字符组成，问题在于合并相邻的两个 nibble。Base64 的每 3 个字节由 4 个字符组成，24 位跨越了字节边界，输出还要从 4 字节一组压紧为 3 字节一组。x86 与 NEON 在这两个问题上采用了两种组织方式。x86 把字符按原顺序装进寄存器，再用相邻乘加与 permute 在寄存器内拼位。NEON 用结构化 load（structured load）在读入时就按位置拆开，再用结构化 store 交错写回。

先修：第 1 章（平移比较）、第 3 章（permute 与 `TBL`/`TBX`）。练习 `base64_skip_whitespace` 可以用到第 5 章的 compress。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、Base64 查找表、各实现的声明和 `*_impls()` 列表 |
| `scalar.cpp` | 标量参考实现，以及原生实现共用的标量尾部与末组处理 |
| `x86.cpp` | Hex 的 AVX-512BW 实现，Base64 的 AVX-512VBMI 实现 |
| `neon.cpp` | NEON 实现 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 差分测试、穷举的字符对与 pad bits、逐位置篡改、保护页测试 |

```sh
cmake --build --preset release && ./build/release/labs/14_encoding/ch14_test
```

## 14.1 Hex 解码：契约与标量参考

我们先写出契约。两个解码器共用同一个返回类型 `Decoded = std::optional<std::vector<std::uint8_t>>`，非法输入返回 `std::nullopt`，合法输入返回解码后的字节。

```cpp file=kernels.hpp
// ---- Hex 解码 ----
// 每两个字符解码为一个字节，前一个字符是高 nibble。'0'..'9'、'a'..'f'、'A'..'F' 均接受。
// 奇数长度或含其他字节时返回 nullopt；空输入得到空向量。
using DecodeFn = Decoded(Bytes in);
```

我们让函数自己分配输出，因为输出长度完全由输入长度决定，调用者不需要预先估计缓冲区。代价是每次调用一次堆分配。需要复用缓冲区的调用者可以直接用下面的 `hex_decode_into_scalar` 一类接口，本章的原生实现在尾部也调用它。

单个字符的映射用第 1 章的平移比较。

```cpp file=scalar.cpp
std::uint8_t hex_value(std::uint8_t c) {
  const auto digit = static_cast<std::uint8_t>(c - '0');
  if (digit <= 9) {
    return digit;
  }
  // | 0x20 把 'A'..'F' 变成 'a'..'f'；只有这 12 个字节在 | 0x20 之后落进 'a'..'f'。
  const auto letter = static_cast<std::uint8_t>((c | 0x20) - 'a');
  if (letter <= 5) {
    return static_cast<std::uint8_t>(letter + 10);
  }
  return 0xFF;
}
```

数字的判断与第 1 章的 `is_upper` 相同：`c - '0'` 在 `uint8_t` 上回绕，只有 `'0'..'9'` 落在 0..9。字母的判断先按位或 `0x20`。ASCII 中大写与小写字母只差第 5 位，或上 `0x20` 后 `'A'..'F'` 与 `'a'..'f'` 重合，于是一次平移比较同时检查两种大小写。

按位或会把一些非字母也改掉，所以要确认它不引入误判。`c | 0x20` 落在 `0x61..0x66` 当且仅当 `c` 落在 `0x41..0x46` 或 `0x61..0x66`，恰好是 12 个十六进制字母。几个边界字节可以手算：`'F' = 0x46` 得 `0x66 - 0x61 = 5`，通过，值为 15。`'G' = 0x47` 得 6，不通过。`'@' = 0x40` 得 `0x60 - 0x61`，回绕为 255，不通过。`0xC1` 或上 `0x20` 是 `0xE1`，也不通过。

`hex_decode_into_scalar` 每次取两个字符，`hi << 4 | lo` 得到一个字节。非法字符返回 `0xFF`，它与合法值 0..15 的区别在高 4 位，所以一次 `(hi | lo) & 0xF0` 检查两个字符。例如 `"C3a9"` 的四个值是 12、3、10、9，输出为 `12 * 16 + 3 = 195 = 0xC3` 与 `10 * 16 + 9 = 169 = 0xA9`。

## 14.2 Hex 的 AVX-512BW 实现：相邻乘加

AVX-512 版本一次读 64 个字符，产出 32 个字节。分类与映射是 14.1 节公式的逐 lane 版本，新的步骤是把相邻两个 nibble 合并成一个字节。

```cpp file=x86.cpp
  for (; n - i >= 64; i += 64) {
    const __m512i c = _mm512_loadu_si512(in.data() + i);
    const __m512i digit = _mm512_sub_epi8(c, zero_char);
    const __m512i letter = _mm512_sub_epi8(_mm512_or_si512(c, case_bit), a_char);
    const __mmask64 is_digit = _mm512_cmple_epu8_mask(digit, nine);
    const __mmask64 is_letter = _mm512_cmple_epu8_mask(letter, five);
    if ((is_digit | is_letter) != ~__mmask64{0}) {
      return std::nullopt;
    }
    // is_digit 为 1 的 lane 取 digit，其余取 letter + 10。
    const __m512i v = _mm512_mask_blend_epi8(is_digit, _mm512_add_epi8(letter, ten), digit);
    // 每个 16 位 lane 得到 hi * 16 + lo <= 255，截断收窄不丢信息。
    const __m512i pairs = _mm512_maddubs_epi16(v, weights);
    _mm256_storeu_si256(reinterpret_cast<__m256i *>(out.data() + i / 2),
                        _mm512_cvtepi16_epi8(pairs));
  }
```

两次无符号比较得到两个 `__mmask64`。合法字符要么是数字要么是字母，所以两者的并必须是全 1，否则整个输入非法，函数立即返回。`_mm512_mask_blend_epi8(k, a, b)` 在 `k` 的位为 1 时取 `b`，为 0 时取 `a`，这里数字取 `digit`，字母取 `letter + 10`。至此 `v` 的每个字节是 0..15 的 nibble 值，顺序与输入字符相同。

`_mm512_maddubs_epi16(a, b)` 把 `a` 当作无符号字节、`b` 当作有符号字节，逐字节相乘后把相邻两个积相加，饱和到 16 位有符号数。记 `a[j]` 为第 j 个字节，结果的 16 位 lane k 是 `a[2k] * b[2k] + a[2k + 1] * b[2k + 1]`。我们需要的是 `v[2k] * 16 + v[2k + 1] * 1`，所以 `b` 的字节按地址顺序应当是 `16, 1, 16, 1, ...`。

常量要从这个字节序列反推。`_mm512_set1_epi16(x)` 把 16 位数 `x` 复制到每个 16 位 lane。x86 是小端序，lane 的低地址字节存 `x` 的低 8 位，高地址字节存高 8 位。我们要低地址字节为 `16 = 0x10`、高地址字节为 `1 = 0x01`，把高字节写在左边，得到 `x = 0x01 << 8 | 0x10 = 0x0110`。若写成 `0x1001`，结果变为 `hi + 16 * lo`，两个 nibble 的位置对调。测试 `Ch14.MultiplyAddConstants` 把字节序列 `[16, 1]` 按本机字节序读成 16 位整数，检查它等于 `0x0110`。

乘加的结果至多是 `15 * 16 + 15 = 255`，远低于饱和界 32767，而且 16 和 1 作为有符号字节都是正数，所以符号与饱和都不影响结果。`_mm512_cvtepi16_epi8`（`vpmovwb`）把 32 个 16 位 lane 截断为 32 个字节，结果是 `__m256i`。高 8 位全为 0，截断不丢信息。以 `"C3a9"` 为例，`v` 的前四个字节是 12、3、10、9，乘加得到两个 16 位 lane `0x00C3` 与 `0x00A9`，收窄后是字节 `0xC3`、`0xA9`。

合并相邻 nibble 也可以只用移位。把 `v` 看作 16 位 lane，值为 `hi + 256 * lo`，`(v << 4) | (v >> 8)` 的低字节恰好是 `hi * 16 + lo`。这需要两次移位和一次或，`vpmaddubsw` 一条指令完成同样的事，所以我们选用乘加。

## 14.3 Hex 的 NEON 实现：LD2 拆分

NEON 版本不在寄存器里合并相邻字节，它在 load 时就把高 nibble 字符与低 nibble 字符分开。`vld2q_u8` 读 32 个字节，把偶数位置的字节放进 `val[0]`，奇数位置的字节放进 `val[1]`，即一次完成 2 路解交错（deinterleave）。以 `"C3a9"` 开头的 32 个字符为例：

```
内存：    C  3  a  9  ...    字符 0..31
val[0]：  C  a  ...          字符 0, 2, 4, ..., 30，各输出字节的高 nibble 字符
val[1]：  3  9  ...          字符 1, 3, 5, ..., 31，各输出字节的低 nibble 字符
```

拆分后，输出字节 j 的两个字符都在 lane j 上，合并时不再需要跨 lane 移动数据。

```cpp file=neon.cpp
uint8x16_t hex_nibbles(uint8x16_t c, uint8x16_t &ok) {
  const uint8x16_t digit = vsubq_u8(c, vdupq_n_u8('0'));
  const uint8x16_t letter = vsubq_u8(vorrq_u8(c, vdupq_n_u8(0x20)), vdupq_n_u8('a'));
  const uint8x16_t is_digit = vcleq_u8(digit, vdupq_n_u8(9));
  const uint8x16_t is_letter = vcleq_u8(letter, vdupq_n_u8(5));
  ok = vorrq_u8(is_digit, is_letter);
  return vbslq_u8(is_digit, digit, vaddq_u8(letter, vdupq_n_u8(10)));
}
```

`hex_nibbles` 是 14.1 节公式的 16 lane 版本。比较结果是逐 lane 的 `0xFF` 或 `0x00`，`vbslq_u8(m, a, b)` 按位选择，`m` 为 1 的位取 `a`，其余取 `b`。主循环每次用 `vld2q_u8` 读 32 个字符，对拆开的两个向量各调用一次 `hex_nibbles`。

```cpp file=neon.cpp
  for (; n - i >= 32; i += 32) {
    // LD2：偶数位置的字符（高 nibble）进 val[0]，奇数位置的字符（低 nibble）进 val[1]。
    const uint8x16x2_t c = vld2q_u8(in.data() + i);
    uint8x16_t ok_hi, ok_lo;
    const uint8x16_t hi = hex_nibbles(c.val[0], ok_hi);
    const uint8x16_t lo = hex_nibbles(c.val[1], ok_lo);
    all_ok = vandq_u8(all_ok, vandq_u8(ok_hi, ok_lo));
    // SLI：hi 左移 4 位插入 lo，保留 lo 的低 4 位。
    vst1q_u8(out.data() + i / 2, vsliq_n_u8(lo, hi, 4));
  }
  // 横向归约放在循环外，每次调用只做一次。
  if (vminvq_u8(all_ok) != 0xFF || !hex_decode_into_scalar(in.subspan(i), out.data() + i / 2)) {
    return std::nullopt;
  }
```

拆分后 `hi` 的 lane j 是第 j 个输出字节的高 nibble，`lo` 的 lane j 是低 nibble。合并只需 `(hi << 4) | lo`。`vsliq_n_u8(lo, hi, 4)`（shift left and insert）把 `hi` 左移 4 位后写入，保留 `lo` 的低 4 位，一条指令完成移位与或。仍以 `"C3a9"` 开头的输入为例，`hi` 的前两个 lane 是 12、10，`lo` 的前两个 lane 是 3、9，SLI 得到 `0xC3`、`0xA9`。

两个版本检查非法字符的位置不同。x86 版本每块检查一次 mask，mask 寄存器可以直接搬进通用寄存器做整数比较。NEON 的比较结果在向量中，判断"是否全为 `0xFF`"要做一次横向归约 `vminvq_u8`，再把结果搬到通用寄存器。我们把每块的 `ok` 用 AND 累积在 `all_ok` 中，循环结束后归约一次。代价是非法输入也会被处理到最后一块，这对正确性没有影响，因为此时函数丢弃 `out`。

| | AVX-512BW | NEON |
|---|---|---|
| 每次处理 | 64 字符 → 32 字节 | 32 字符 → 16 字节 |
| 高低 nibble 的分离 | 不分离，留在相邻字节 | `vld2q_u8` 在 load 时分离 |
| 合并 | `vpmaddubsw` 乘加后 `vpmovwb` 收窄 | `vsliq_n_u8` |
| 非法字符 | 每块检查 mask 的并 | 累积后在循环外 `vminvq_u8` |

表的中间两行是本章的主线：同一个"相邻两个值合成一个"的操作，x86 在寄存器内用乘加完成，NEON 用结构化 load 把相邻关系转换为跨寄存器的同 lane 关系。

## 14.4 Base64：4 个 sextet 到 3 个字节

Base64 把每个字符映射为一个 6 位的数，称为 sextet。标准字母表依次是 `A-Z`（0..25）、`a-z`（26..51）、`0-9`（52..61）、`+`（62）、`/`（63）。4 个 sextet `a, b, c, d` 共 24 位，解码为 3 个字节：

```
x0 = (a << 2) | (b >> 4)
x1 = (b << 4) | (c >> 2)      // 只保留各字节的低 8 位
x2 = (c << 6) | d
```

这三行是伪代码，`<<` 之后截断到 8 位。`a` 的 6 位全部进入 `x0`，`b` 被拆成高 2 位（进 `x0`）与低 4 位（进 `x1`），`c` 被拆成高 4 位与低 2 位，`d` 全部进入 `x2`。以 `"TWFu"` 为例，四个 sextet 是 `T = 19`、`W = 22`、`F = 5`、`u = 46`。`x0 = 76 | 1 = 77`，`x1 = (352 & 255) | 1 = 96 | 1 = 97`，`x2 = (320 & 255) | 46 = 64 | 46 = 110`，即 `"Man"`。

输入长度不是 3 的倍数时，末组只编码 1 或 2 个字节，用 `=` 补齐到 4 个字符，这就是 padding。末组 `xx==` 编码 1 个字节，它的 8 位来自 `a` 的 6 位与 `b` 的高 2 位，`b` 的低 4 位不进入任何输出。末组 `xxx=` 编码 2 个字节，`c` 的低 2 位同样被丢弃。编码器总把这些 pad bits 写成 0，所以一个字节序列只有一种合法编码。

以 `"Man"` 的前缀为例。`"M" = 0x4D = 0b01001101`，前 6 位 `010011 = 19` 是 `T`，剩下的 2 位 `01` 补 4 个 0 成为 `010000 = 16`，即 `Q`，于是 `"M"` 编码为 `"TQ=="`。`"Ma"` 的 16 位 `01001101 01100001` 分成 `010011`、`010110`、`0001` 三段，最后一段补 2 个 0 得 `000100 = 4`，即 `E`，于是 `"Ma"` 编码为 `"TWE="`。两个例子补的 0 就是 pad bits。

我们的契约是严格的：

```cpp file=kernels.hpp
// ---- 严格 Base64 解码（RFC 4648 标准字母表 A-Z a-z 0-9 + /）----
// 不接受空白；长度必须是 4 的倍数；'=' 只能出现在末组，形如 xx== 或 xxx=；
// 要求 canonical pad bits：xx== 中第二个 sextet 的低 4 位为零，xxx= 中第三个 sextet 的低 2 位为零。
// 违反任一条返回 nullopt；空输入得到空向量。
```

要求 canonical pad bits 的理由是解码的单射性，即不同的合法编码文本解码出不同的字节序列。若接受非零 pad bits，`"QQ=="` 与 `"QR=="` 都解码为 `"A"`，两个不同的字符串表示同一数据，基于编码文本做比较或签名的系统会因此出错。

具体地，`Q = 16 = 0b010000`，`R = 17 = 0b010001`。两者的高 2 位相同，`x0 = (16 << 2) | (16 >> 4) = 65 = 'A'`。`Q` 的低 4 位为 0，`R` 的低 4 位为 1，所以 `"QQ=="` 合法而 `"QR=="` 被拒绝。`xxx=` 的例子是 `"QUI="`（`I = 8`，低 2 位为 0，解码为 `"AB"`）与 `"QUJ="`（`J = 9`，被拒绝）。

宽松的解码器可能接受空白、缺省 padding 或非零 pad bits。这些规则不能在同一个 API 中悄悄混用，所以契约逐条写明。

## 14.5 Base64 的标量参考

三个实现共用一张 128 项的查找表，ASCII 码不在字母表中的位置填 `0x80`。

```cpp file=kernels.hpp
inline constexpr std::array<std::uint8_t, 128> kBase64Table = [] {
  std::array<std::uint8_t, 128> t{};
  t.fill(0x80);
  constexpr char alphabet[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  for (std::uint8_t v = 0; v < 64; ++v) {
    t[static_cast<std::uint8_t>(alphabet[v])] = v;
  }
  return t;
}();
```

合法 sextet 小于 64，最高位为 0。非法项的最高位为 1，所以把若干个查表结果按位或，再看最高位，就能一次判断它们是否都合法。`'='`（`0x3D`）在表中也是 `0x80`，它只在末组由专门的代码处理。字节 `>= 0x80` 不在表中，标量版本先比较再查表，向量版本用另一种办法检出它们（14.6 节）。

标量解码分成两部分。`base64_groups_scalar` 解码不含 padding 的完整组，逐组套用 14.4 节的公式。`base64_last_scalar` 处理末组：

```cpp file=scalar.cpp
int base64_last_scalar(Bytes g, std::uint8_t *out) {
  const std::uint8_t a = base64_value(g[0]), b = base64_value(g[1]);
  if ((a | b) & 0x80) {
    return -1;
  }
  out[0] = static_cast<std::uint8_t>(a << 2 | b >> 4);
  if (g[2] == '=') {
    // xx==：b 的低 4 位没有落进任何输出字节，canonical 编码要求它们为零。
    return g[3] == '=' && (b & 0x0F) == 0 ? 1 : -1;
  }
  const std::uint8_t c = base64_value(g[2]);
  if (c & 0x80) {
    return -1;
  }
  out[1] = static_cast<std::uint8_t>(b << 4 | c >> 2);
  if (g[3] == '=') {
    return (c & 0x03) == 0 ? 2 : -1; // xxx=：c 的低 2 位同理
  }
  const std::uint8_t d = base64_value(g[3]);
  if (d & 0x80) {
    return -1;
  }
  out[2] = static_cast<std::uint8_t>(c << 6 | d);
  return 3;
}
```

前两个字符必须是字母表字符，`=` 在这里映射为 `0x80`，于是 `"Q==="`、`"===="` 被拒绝。第三个字符是 `=` 时，第四个也必须是 `=`，否则形如 `"QQ=A"` 的输入被拒绝。第四个字符是 `=` 时只检查 `c` 的 pad bits。函数在失败前可能已经写了 `out[0]`，调用者此时整体返回 `nullopt`，不使用这些字节。下面的 `base64_finish_scalar` 把完整组与末组接起来。

```cpp file=scalar.cpp
Decoded base64_finish_scalar(Bytes in, std::size_t i, std::vector<std::uint8_t> out) {
  if (in.empty()) {
    return out;
  }
  const std::size_t last = in.size() - 4; // 末组起点
  if (!base64_groups_scalar(in.subspan(i, last - i), out.data() + i / 4 * 3)) {
    return std::nullopt;
  }
  const int k = base64_last_scalar(in.subspan(last), out.data() + last / 4 * 3);
  if (k < 0) {
    return std::nullopt;
  }
  out.resize(last / 4 * 3 + static_cast<std::size_t>(k));
  return out;
}
```

`base64_finish_scalar` 是三个实现共用的收尾：从字符位置 `i` 起解码到末组之前，再解码末组，最后把 `out` 截到实际长度。调用者按上界 `in.size() / 4 * 3` 分配 `out`，因为 padding 的个数要读到末组才知道。标量参考就是 `base64_finish_scalar(in, 0, ...)`，原生实现用向量循环处理前若干个 64 字符块，再从块后的位置 `i` 调用它。`'='` 只在末组被识别，所以 `"QQ==QQ=="` 的第一组被 `base64_groups_scalar` 拒绝。

原生实现的向量循环只处理末组之前的字符，即使末组没有 padding 也是如此。这样向量路径只需判断"是否全是字母表字符"，`=` 在其中一律非法。练习 `padding_and_carry` 讨论为什么末组不能混进普通组一起解码。按这个划分，长度至少 68 的输入才进入 64 字符的向量循环。

## 14.6 Base64 的 AVX-512VBMI 实现

AVX-512 版本一次读 64 个字符，即 16 组，产出 48 个字节。它分四步：(i) 查表得到 sextet，(ii) 检出非法字符，(iii) 用两次乘加把每组 4 个 sextet 拼成一个 24 位数，(iv) 用 `vpermb` 把每组 4 个字节中的 3 个有效字节压紧。

```cpp file=x86.cpp
  for (; last - i >= 64; i += 64) {
    const __m512i c = _mm512_loadu_si512(in.data() + i);
    // 索引第 6 位选 table_hi，第 7 位被忽略：>= 0x80 的字节靠与 c 的 OR 检出。
    const __m512i s = _mm512_permutex2var_epi8(table_lo, c, table_hi);
    if (_mm512_movepi8_mask(_mm512_or_si512(s, c)) != 0) {
      return std::nullopt;
    }
    const __m512i ab_cd = _mm512_maddubs_epi16(s, merge_ab);        // 16 位：a*64+b、c*64+d
    const __m512i abcd = _mm512_madd_epi16(ab_cd, merge_abcd);      // 32 位：ab*4096+cd
    const __m512i packed = _mm512_permutexvar_epi8(pack, abcd);     // 每组 3 个字节，共 48 个
    _mm512_mask_storeu_epi8(out.data() + i / 4 * 3, low48, packed); // 只写 48 字节
  }
```

**查表。** `_mm512_permutex2var_epi8(a, idx, b)`（`vpermi2b` 或 `vpermt2b`，两者只差覆盖哪个源寄存器）把 `a` 与 `b` 拼成一张 128 字节的表。索引字节的低 6 位在 64 字节内选位置，第 6 位选 `a` 或 `b`，第 7 位被忽略。我们把 `kBase64Table` 的前 64 项装进 `table_lo`，后 64 项装进 `table_hi`，于是字符本身就是索引，一条指令完成 64 个字符的分类与映射。在本机 GCC 14.2 的输出中，它被编译为 `vpermt2b`。

例如 `'T' = 0x54 = 0b0101_0100`，第 6 位为 1，低 6 位为 20，查到 `table_hi[20] = kBase64Table[84] = 19`。`'+' = 0x2B = 43` 的第 6 位为 0，查到 `table_lo[43] = 62`。

**检出非法字符。** 字母表外的 ASCII 字符查到 `0x80`。`>= 0x80` 的字节因为第 7 位被忽略，会查到 `c & 0x7F` 的表项，例如 `0xC1` 查到 `'A'` 的 0。这两类字节在 `s | c` 中最高位都为 1，合法字符的 `s` 与 `c` 最高位都为 0。`_mm512_movepi8_mask` 把 64 个字节的最高位收集为一个 `__mmask64`，非零即非法。

**拼位。** 每组 4 个 sextet 位于一个 32 位 lane 的字节 0..3，依次是 `a, b, c, d`。第一步把相邻两个 sextet 合成 12 位：

- `_mm512_maddubs_epi16(s, merge_ab)` 要让每组的 4 个字节依次乘 `64, 1, 64, 1`，这样低 16 位是 `a * 64 + b = (a << 6) | b`，高 16 位是 `(c << 6) | d`。常量按 14.2 节的方法反推：`_mm512_set1_epi32` 把 32 位数复制到每个 32 位 lane，小端序下字节 0 是最低 8 位。把字节 3、2、1、0 从左到右写成 `01`、`40`、`01`、`40`（`0x40 = 64`），得到 `0x01400140`。两个积的和不超过 `63 * 64 + 63 = 4095`，不触发饱和。
- `_mm512_madd_epi16(x, m)` 把 16 位有符号数两两相乘，相邻两个积相加为 32 位。结果的 32 位 lane 是 `x` 的低 16 位乘 `m` 的低 16 位，加上 `x` 的高 16 位乘 `m` 的高 16 位。我们要低半 `ab` 乘 4096、高半 `cd` 乘 1，把高半写在左边，`0x0001` 接 `0x1000`，得到 `merge_abcd = 0x00011000`。结果是 `ab * 4096 + cd = (a << 18) | (b << 12) | (c << 6) | d`。4096 与 1 作为 int16 都是正数，和至多 `4095 * 4096 + 4095 = 2^24 - 1`，不会溢出 int32。

两个常量与 hex 的 `0x0110` 按同一规则推导，`Ch14.MultiplyAddConstants` 也检查了它们。每个乘数放在它要乘的元素在 lane 中的位置，数值是 2 的 k 次幂，k 是该元素在这一步需要左移的位数。`a` 在最终结果中左移 18 = 6 + 12 位，来自两次乘法的 64 与 4096。

**压紧。** 24 位数 `(a << 18) | (b << 12) | (c << 6) | d` 按小端序存放时，字节 0 是位 0..7，即 `(c << 6) | d` 的低 8 位，也就是 `x2`。字节 1 是位 8..15，由 `c` 的高 4 位与 `b` 的低 4 位组成，即 `x1`。字节 2 是 `x0`，字节 3 为 0。每组的输出顺序是 `x0, x1, x2`，所以输出字节 `j` 取第 `j / 3` 组的字节 `2 - j % 3`：

```cpp file=x86.cpp
// 输出字节 j 属于第 j / 3 组；组内 32 位值的字节 2、1、0 依次是 x0、x1、x2。
constexpr std::array<std::uint8_t, 64> kPack48 = [] {
  std::array<std::uint8_t, 64> t{};
  for (std::size_t j = 0; j < 48; ++j) {
    t[j] = static_cast<std::uint8_t>(4 * (j / 3) + 2 - j % 3);
  }
  return t;
}();
```

索引表的前 6 项是 `2, 1, 0, 6, 5, 4`，每组的字节 3 从不被选中。`vpermb` 之后结果的前 48 个字节是输出，后 16 个字节无意义。`_mm512_mask_storeu_epi8` 用低 48 位为 1 的 mask 只写前 48 个字节，被屏蔽的字节不写入内存，所以输出缓冲区不需要额外的余量。

以 `"TWFu"` 为一组跟踪一遍。sextet 为 19、22、5、46。第一次乘加得到 `19 * 64 + 22 = 1238` 与 `5 * 64 + 46 = 366`。第二次乘加得到 `1238 * 4096 + 366 = 5071214 = 0x004D616E`，小端序的字节是 `6E 61 4D 00`。索引 `2, 1, 0` 取出 `4D 61 6E`，即 `"Man"`。

本实现所需的 `vpermi2b` 与 `vpermb` 都属于 AVX-512VBMI，所以函数标注 `target("avx512f,avx512bw,avx512vbmi")`，`decode_base64_impls()` 用 `cpu::avx512vbmi()` 检查。只有 AVX-512BW 的 CPU 没有 128 字节查表，要改用 `vpshufb` 按 nibble 分类，第 4 章的方法适用于此。

## 14.7 Base64 的 NEON 实现：LD4 与 ST3

NEON 版本用结构化 load 与 store 完成重排。`vld4q_u8` 是 14.3 节 `vld2q_u8` 的 4 路版本，读 64 个字节，把字节 `4j + k` 放进 `val[k]` 的 lane j。Base64 的第 j 组恰好是字符 `4j .. 4j + 3`，所以四个向量依次是 16 组的 `a`、`b`、`c`、`d`。

查表有两种选择。第一种按范围判断，字母表分五类（`A-Z`、`a-z`、`0-9`、`+`、`/`），每类一次平移比较，再按类别加不同的偏移。第二种直接查 128 项表。`vqtbl4q_u8` 以四个寄存器为一张 64 字节的表，128 项要查两次。我们选查表，因为它与 x86 和标量共用 `kBase64Table`，非法字符的检出方式也与 x86 相同。两张表占 8 个向量寄存器，AArch64 有 32 个，循环中仍有足够的寄存器。

```cpp file=neon.cpp
uint8x16_t base64_sextets(uint8x16_t c, const uint8x16x4_t &lo, const uint8x16x4_t &hi) {
  return vqtbx4q_u8(vqtbl4q_u8(lo, c), hi, vsubq_u8(c, vdupq_n_u8(64)));
}
```

第一次用 `TBL` 以 `c` 查前 64 项，`c >= 64` 时输出 0。第二次用 `TBX` 以 `c - 64` 查后 64 项，越界时保留第一次的结果，这是第 3 章 3.3 节的串表方法。逐类读：`c < 64` 时 `c - 64` 回绕到 192..255，`TBX` 保留 `TBL` 的查表结果。`64 <= c < 128` 时 `TBL` 输出 0，`TBX` 用 `c - 64` 查到正确的项。`c >= 128` 时两次都越界，结果为 0。最后这类与 x86 的情形相同，都靠 `s | c` 的最高位检出。主循环每次用 `vld4q_u8` 读 64 个字符，即 16 组。

```cpp file=neon.cpp
  for (; last - i >= 64; i += 64) {
    // LD4：字符 4j + k 进 val[k] 的 lane j，四个向量依次是各组的 a、b、c、d。
    const uint8x16x4_t c = vld4q_u8(in.data() + i);
    const uint8x16_t a = base64_sextets(c.val[0], table_lo, table_hi);
    const uint8x16_t b = base64_sextets(c.val[1], table_lo, table_hi);
    const uint8x16_t s2 = base64_sextets(c.val[2], table_lo, table_hi);
    const uint8x16_t d = base64_sextets(c.val[3], table_lo, table_hi);
    // 非法字符的 sextet 或字符本身的最高位为 1。
    bad = vorrq_u8(bad, vorrq_u8(vorrq_u8(a, c.val[0]), vorrq_u8(b, c.val[1])));
    bad = vorrq_u8(bad, vorrq_u8(vorrq_u8(s2, c.val[2]), vorrq_u8(d, c.val[3])));
    uint8x16x3_t x;
    x.val[0] = vorrq_u8(vshlq_n_u8(a, 2), vshrq_n_u8(b, 4));
    x.val[1] = vorrq_u8(vshlq_n_u8(b, 4), vshrq_n_u8(s2, 2));
    x.val[2] = vorrq_u8(vshlq_n_u8(s2, 6), d);
    // ST3：x0、x1、x2 的 lane j 交错写到输出 3j、3j + 1、3j + 2。
    vst3q_u8(out.data() + i / 4 * 3, x);
  }
  if (vmaxvq_u8(bad) & 0x80) {
    return std::nullopt;
  }
```

拆分之后，14.4 节的三行公式可以逐行写成向量代码。`a`、`b`、`s2`、`d` 的 lane j 是第 j 组的四个 sextet（`c` 已用作字符向量的名字，第三个 sextet 记为 `s2`）。`vshlq_n_u8` 是逐字节左移，溢出的高位被丢弃，这正是公式中"只保留低 8 位"的语义。`x.val[k]` 的 lane j 是第 j 组的输出字节 `xk`。`vst3q_u8` 是 `vld3q_u8` 的逆操作，把三个向量的 lane j 依次写到 `3j`、`3j + 1`、`3j + 2`，一次写出 48 个字节。非法字符的检出与 hex 版本相同，在 `bad` 中累积，循环结束后用 `vmaxvq_u8` 归约一次。

以 `"TWFu"` 作为第 0 组，`a`、`b`、`s2`、`d` 的 lane 0 是 19、22、5、46。`x.val[0]` 的 lane 0 是 `(76 & 255) | 1 = 77`，`x.val[1]` 的 lane 0 是 `(352 & 255) | 1 = 97`，`x.val[2]` 的 lane 0 是 `(320 & 255) | 46 = 110`，`vst3q_u8` 把它们写到输出字节 0、1、2。

| | AVX-512VBMI | NEON |
|---|---|---|
| 每次处理 | 64 字符 → 48 字节 | 64 字符 → 48 字节 |
| 字符查表 | `vpermi2b`，一条指令 128 项 | `TBL` + `TBX`，每个向量两条 |
| 组内位置 | 留在 32 位 lane 的字节 0..3 | `vld4q_u8` 拆到四个寄存器 |
| 拼位 | `vpmaddubsw` + `vpmaddwd` | 逐字节移位与或 |
| 输出排列 | `vpermb` 压紧，masked store 写 48 字节 | `vst3q_u8` 交错写出 |

表中后三行是两种组织方式的分界。x86 保持字符的原始顺序，组内的位拼接与组间的压紧都在寄存器内完成，需要两个乘加常量和一张 permute 索引表。NEON 在 load 时把"组内位置"变成"寄存器编号"，此后的计算全是同 lane 运算，排列交给结构化 store。拼位在 NEON 上用 5 次移位与 3 次或，没有乘法。x86 版本在本机、NEON 版本在 qemu 下通过了同一组测试。NEON 只验证了正确性，本章不比较两者的速度。

## 14.8 空白、流式解码与 URL-safe 字母表

本节只讨论两种常见的契约变体，不给实现。

MIME 等格式在 Base64 文本中插入换行，允许空白的解码器要先区分三类字节：字母表字符、空白与非法字节。最简单的做法分两遍：第一遍按第 5 章的方法删去空白，得到一个紧凑的字符串，第二遍调用本章的严格解码器。两遍的额外代价是一次中间缓冲区的写和读。

融合成一遍时，每块先分类，再用 compress 把非空白字符移到块的前部。压缩后的字符数一般不是 4 的倍数，例如一块 64 个字符中有 2 个换行时，剩下 62 个字符，即 15 个完整组与 2 个多余的字符。这 2 个字符要带到下一块，与下一块的前 2 个有效字符组成一组。若每块独立解码，这些跨块的组就会丢失。跨块状态还要记录是否已经遇到 `=`，因为 `=` 之后只允许空白。练习 `padding_and_carry` 的第二问要求写出这一状态。

URL-safe 字母表（RFC 4648 第 5 节）把 `+` 与 `/` 换成 `-` 与 `_`，且常常省略 padding。换字母表只改 `kBase64Table` 的两项，向量代码不变。省略 padding 改变的是末组规则：长度不再要求是 4 的倍数，剩 2 或 3 个字符的末组按 `xx` 与 `xxx` 解码，pad bits 规则不变。一个解码器应当明确选择一种字母表和一种 padding 策略，同时接受 `+` 与 `-` 的解码器会让同一数据有多种编码。

## 测试

`test.cpp` 中的参考值来自测试内独立的代码：`hex_ref` 直接在 `"0123456789abcdef"` 与大写字符串中查找字符，`base64_encode_ref` 是一个按定义写的编码器。被测的解码器与标量参考都对照这些值。

Hex 的测试覆盖四类输入。(i) 全部 256 × 256 个字符对：每对放进 128 个字符的输入中，位置随字符对编号在 64 个偶数位置间轮换，使 AVX-512 两个块与 NEON 四个块的每个 lane 都被检查到。(ii) 0 到 100 字节的随机数据，编码时随机混用大小写，再检查补一个字符或删一个字符后的奇数长度被拒绝。(iii) 200 个字符的合法输入，在每个位置分别注入 `'/'`、`':'`、`'@'`、`'G'`、`` '`' ``、`'g'`、`0x00`、`0xB0`、`0xC1`、`0xE1`、`0xFF`。这些字节位于各个区间的两侧，后四个检查最高位被置位的字节不会因 `| 0x20` 而误判。(iv) 保护页测试把输入贴着不可访问页放置。

Base64 的测试覆盖六类输入。(i) 手算的例子，包括 `"TQ=="`、`"TWE="`、`"QR=="` 与 `"QUJ="`。(ii) 末组的穷举：`"Q?=="` 与 `"QU?="` 的 `?` 取遍 256 个字节值，检查只有 pad bits 为零的字母表字符被接受（各 4 个与 16 个）。(iii) 全部 1 字节与 2 字节的数据，前面加 48 个随机字节，使编码先经过一个完整的 64 字符向量块，再进入末组。(iv) 0 到 300 字节与 3000 字节的随机数据往返，跨越多个块。

后两类针对块内位置与错误处理。(v) 字母表循环平移 64 次，每个字符在块内的每个位置都出现一次。(vi) 逐位置篡改：对 100、101、102 字节数据的编码（末组分别是 `xx==`、`xxx=` 与无 padding），把每个位置换成 14 个非法字节或 `=` 之一。除了末两个位置换成 `=`，其余情形都必须被拒绝。末两个位置换成 `=` 时，结果须与标量一致，被接受时须能重新编码回同一字符串。

`Ch14.MultiplyAddConstants` 把 14.2 与 14.6 节按地址顺序写出的乘数字节读成整数，检查三个乘加常量 `0x0110`、`0x01400140`、`0x00011000`。

```sh
./build/release/labs/14_encoding/ch14_test --gtest_filter='Ch14.*'
```

在本机 x86 上全部测试约 30 ms。NEON 版本已在 qemu 下验证正确性（`make aarch64`）。

## 练习

#### 练习 `encode_hex`（推荐）

在 `exercises.cpp` 中实现 `encode_hex_scalar` 与本机对应的原生版本：每个字节写成两个小写 hex 字符，高 nibble 在前。AVX-512 版本每次读 32 个字节，用 `_mm512_cvtepu8_epi16` 拓宽为 32 个 16 位 lane，用移位把高 nibble 放进 lane 的低地址字节、低 nibble 放进高地址字节，再用 `vpshufb` 以 `"0123456789abcdef"` 为表把 nibble 映射为字符，写出 64 个字符。NEON 版本每次读 16 个字节，分别取出高、低 nibble，用 `vqtbl1q_u8` 查表，再用 `vst2q_u8` 交错写出。它与 14.3 节的 `vld2q_u8` 互逆。`Ch14Exercise.EncodeHex` 检查全部 256 个字节值、长度 0 到 200 的往返，以及 `2n` 之后的字节没有被写。

#### 练习 `base64_skip_whitespace`（实践）

实现 `decode_base64_skip_whitespace`：先删去空格、`'\t'`、`'\n'`、`'\r'`，再调用严格解码器。删空白用标量循环即可，想练习第 5 章时也可以用 compress 指令。注意契约只允许这四个字节，`'\v'` 仍是非法字符。`Ch14Exercise.Base64SkipWhitespace` 在合法编码中随机插入空白和每 76 个字符一次的 `"\r\n"`，并检查 `"QQ= =\n"` 被接受、`"Q Q="` 被拒绝。

#### 练习 `padding_and_carry`（思考）

(i) 解释为什么 `xxx=` 组不能直接按普通 4 字符组解码。考虑 `=` 被当作什么 sextet、会多写几个字节，以及 pad bits 的检查放在哪里。(ii) 在 14.8 节的融合解码中，一块去掉空白后剩下 2 个字符。写出进入下一块时必须保存的全部状态，并说明遇到 `=` 之后状态如何变化。

#### 练习 `encode_base64`（延伸）

实现 Base64 编码，把每 3 个字节变成 4 个字符。NEON 的方向是 14.7 节的逆过程：`vld3q_u8` 拆出 `x0`、`x1`、`x2`，用移位与 AND 算出四个 sextet，用 `vqtbl4q_u8` 查 64 项字母表，`vst4q_u8` 交错写出。AVX-512VBMI 可以先用 `vpermb` 把每 3 个字节扩展到一个 32 位 lane，再从每个 lane 中抽出 4 个 6 位字段，最后用 `vpermb` 查字母表。抽字段可以用移位与 AND，也可以用 `_mm512_multishift_epi64_epi8`，后者为每个输出字节从 64 位 lane 中按任意位偏移取 8 位。用本章的严格解码器做往返测试。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 无符号字节比较 | `_mm512_cmple_epu8_mask` | `vcleq_u8` |
| 按条件选择 | `_mm512_mask_blend_epi8` | `vbslq_u8` |
| 相邻字节乘加 | `_mm512_maddubs_epi16`（`vpmaddubsw`） | |
| 相邻 16 位乘加 | `_mm512_madd_epi16`（`vpmaddwd`） | |
| 16 位截断收窄 | `_mm512_cvtepi16_epi8`（`vpmovwb`） | |
| 移位插入 | | `vsliq_n_u8` |
| 128 项字节查表 | `_mm512_permutex2var_epi8`（`vpermi2b`，VBMI） | `vqtbl4q_u8` + `vqtbx4q_u8` |
| 全宽字节 permute | `_mm512_permutexvar_epi8`（`vpermb`，VBMI） | |
| 字节最高位收集 | `_mm512_movepi8_mask` | `vmaxvq_u8` 后检查最高位 |
| 横向最小值 | | `vminvq_u8` |
| 部分写出 | `_mm512_mask_storeu_epi8` | |
| 结构化 load / store | | `vld2q_u8`、`vld4q_u8` / `vst3q_u8` |

表中 12 行有 8 行只有一侧有 intrinsic，空格对应的工作由另一侧的组织方式承担：NEON 的结构化 load 替代了 x86 的乘加与压紧，x86 的 mask 替代了 NEON 的横向归约。

## 延伸阅读

- [RFC 4648](https://www.rfc-editor.org/rfc/rfc4648)：Base16、Base32、Base64 的定义。第 3.2 节讲 padding，第 3.3 节讲字母表外字符，第 3.5 节讲 canonical encoding 与 pad bits，第 5 节是 URL-safe 字母表。
- Wojciech Muła, Daniel Lemire, [Faster Base64 Encoding and Decoding Using AVX2 Instructions](https://arxiv.org/abs/1704.00605)（ACM TWEB 2018）：用 `vpshufb` 按 nibble 查表的分类方法，以及 `vpmaddubsw` + `vpmaddwd` 的拼位，只有 AVX2 时读这一篇。
- Wojciech Muła, Daniel Lemire, [Base64 encoding and decoding at almost the speed of a memory copy](https://arxiv.org/abs/1910.05109)（Software: Practice and Experience 2020）：本章 14.6 节的 AVX-512VBMI 方案与编码方向的 `vpmultishiftqb`。
- [simdutf](https://github.com/simdutf/simdutf)：生产代码中的 Base64 实现，包括允许空白的解码和 URL-safe 字母表，可对照 14.8 节的跨块状态。
- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html) 与 [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：查 `vpmaddubsw`、`vpermi2b`、`vld4q_u8`、`vst3q_u8`、`vqtbx4q_u8` 的伪代码。
