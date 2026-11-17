# 第 4 章 · 用寄存器查表完成字符分类

文本处理的第一步通常是字符分类：对每个字节回答"它属于集合 S 吗"，得到一张位图。集合只有一两个元素时，逐个比较就够了。集合变大后，比较次数随元素个数增长。本章把一个字节拆成高、低两个 nibble，用两张 16 项的查找表（lookup table）各查一次，再把两个结果按位与，从而用固定数目的指令判断一个字节是否属于集合。

我们以 JSON 的六种结构标点 `, : [ ] { }` 为例，从手推两张表开始，写一个在编译期生成并穷举验证表的 `constexpr` 生成器，再把它映射到 AVX-512BW 的 `vpshufb` 与 NEON 的 `tbl`。本章的表生成器在第 11 章复用，`structural_tables` 与 `structural64_*` 在第 9 章和第 12 章复用。最后一节给出一个两张表无法表达的集合，并说明它需要的是另一种结构。

先修：第 2 章（mask 与位图，NEON 的 `movemask64`），第 3 章（shuffle 与 128 位子块）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 集合定义、表生成器与编译期穷举检查、各实现的声明和 `*_impls()` 列表 |
| `scalar.cpp` | 标量参考实现 |
| `x86.cpp` | AVX-512BW 实现：查表版、比较版、计数、对角线 |
| `neon.cpp` | NEON 实现：查表版、比较版、计数、对角线 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 各实现与标量参考的差分测试 |

```sh
cmake --build --preset release && ./build/release/labs/04_classification/ch04_test
```

## 4.1 字节是 16×16 网格中的点

本节给出查表分类的数学定义。它把"字节属于集合"改写为"两个 nibble 的标签有交集"，后面所有实现都只是这个定义的不同载体。

字节 `x` 的高 nibble 是 `h = x >> 4`，低 nibble 是 `l = x & 0x0F`。把 `h` 当作行号、`l` 当作列号，256 个字节就排成一个 16×16 的网格。例如 `0x5B` 的二进制是 `0101 1011`，高 4 位 `0101` 是 5，低 4 位 `1011` 是 B，所以它位于第 5 行第 B 列。一个矩形是行集合 R 与列集合 C 的乘积 R × C，即所有行号在 R 中、列号在 C 中的点。R 中的行号不必相邻，C 中的列号也不必相邻。例如 4.2 节的矩形 {5, 7} × {B, D} 由 `0x5B`、`0x5D`、`0x7B`、`0x7D` 四个点组成，它们在网格上互不相邻。

设集合 S 能写成 k 个矩形的并，k <= 8。给第 t 个矩形分配标签位（tag bit）`1 << t`。低表 `L[l]` 是所有包含列 `l` 的矩形的标签之或，高表 `H[h]` 是所有包含行 `h` 的矩形的标签之或。于是 `L[l] & H[h]` 的第 t 位为 1，当且仅当 `h` 在第 t 个矩形的行集合中且 `l` 在其列集合中。按位与非零就表示 `x` 至少落在一个矩形中。4.2 节用六个标点逐项算出这两张表。

```cpp file=kernels.hpp
// 两次查表：x 命中当且仅当它所在的行与列共享至少一个标签。
constexpr bool lookup(const NibbleTables &t, std::uint8_t x) {
  return (t.lo[x & 0x0F] & t.hi[x >> 4]) != 0;
}
```

这个定义反过来也限制了能表达的集合。对任意两张表，固定一个标签位 t，令 R_t = `{h : H[h] 的第 t 位为 1}`，C_t = `{l : L[l] 的第 t 位为 1}`。字节 (h, l) 命中，当且仅当存在某个 t 使 h ∈ R_t 且 l ∈ C_t，即它落在矩形 R_t × C_t 中。表项是 8 位字节，t 只有 0 到 7 八个取值，所以任意两张表接受的集合都是至多 8 个矩形的并。任意字节集合都能写成一张 256 项表，但只有一部分能压缩成两张 16 项表。4.7 节给出一个压缩不了的例子。

参考定义直接列出六个字节，不经过任何表：

```cpp file=kernels.hpp
// JSON 的六种结构标点 , : [ ] { }。这是所有实现的参考定义，不依赖任何表。
constexpr bool is_structural_scalar(std::uint8_t x) {
  return x == ',' || x == ':' || x == '[' || x == ']' || x == '{' || x == '}';
}
```

它是 `constexpr`，所以编译期检查（4.3 节）和运行时测试可以共用这一个定义。

## 4.2 手推：六种 JSON 结构标点

六个字节的 ASCII 码是 `,` = `0x2C`、`:` = `0x3A`、`[` = `0x5B`、`]` = `0x5D`、`{` = `0x7B`、`}` = `0x7D`。它们占据第 2、3、5、7 行与第 A、B、C、D 列。下表列出这 4 行 4 列的全部 16 个点，粗体是集合成员，括号中是我们分配的标签。

| 行＼列 | A | B | C | D |
|---|---|---|---|---|
| 2 | `*` | `+` | **`,`**（1） | `-` |
| 3 | **`:`**（2） | `;` | `<` | `=` |
| 5 | `Z` | **`[`**（4） | `\` | **`]`**（4） |
| 7 | `z` | **`{`**（4） | `\|` | **`}`**（4） |

从表中可以看出，`[ ] { }` 恰好占满行 {5, 7} 与列 {B, D} 的乘积，这四个点可以共用一个矩形。`,` 与 `:` 不在同一行也不在同一列，各占一个单点矩形。于是三个矩形是：

| 标签 | 行集合 | 列集合 | 覆盖的字节 |
|---|---|---|---|
| 1 | {2} | {C} | `0x2C` |
| 2 | {3} | {A} | `0x3A` |
| 4 | {5, 7} | {B, D} | `0x5B` `0x5D` `0x7B` `0x7D` |

按 4.1 节的定义逐列、逐行求或，得到 `L[A] = 2`、`L[B] = 4`、`L[C] = 1`、`L[D] = 4`，`H[2] = 1`、`H[3] = 2`、`H[5] = 4`、`H[7] = 4`，其余 24 项为 0。三个矩形只用了 8 个标签位中的 3 个。

两个例子检查这两张表。`0x5B` 查得 `L[B] = 4` 与 `H[5] = 4`，`4 & 4 = 4`，命中。`0x2B`（`+`）查得 `L[B] = 4` 与 `H[2] = 1`，`4 & 1 = 0`，不命中。`+` 的列 B 和行 2 都在集合中出现过，只是属于不同的矩形。

这个反例说明了标签的作用。如果只记录"这一行有成员""这一列有成员"两个布尔值，接受的是行 {2, 3, 5, 7} 与列 {A, B, C, D} 的乘积，共 16 个点，其中 10 个不是标点。标签保留了行与列的配对关系。一个字节命中，要求它的行和列属于同一个矩形。

## 4.3 用 `constexpr` 生成并验证表

手推容易抄错一项。本节用一个 `constexpr` 函数从矩形列表生成两张表，再在编译期穷举 256 个字节，确认生成的表接受的集合与参考定义相同。矩形用 16 位整数表示行集合与列集合，bit k 为 1 表示 nibble k 在集合中。辅助函数 `nibble_set` 把一组 nibble 转成这种整数，例如 `nibble_set({5, 7})` 是 `0x00A0`（bit 5 与 bit 7），`nibble_set({0xB, 0xD})` 是 `0x2800`（bit 11 与 bit 13）。

```cpp file=kernels.hpp
// 不同矩形必须使用不同的标签位。两个矩形共用一位时，查表接受的是
// 行集合之并与列集合之并的乘积，会多出交叉点。
template <std::size_t N> constexpr NibbleTables make_tables(const std::array<Rect, N> &rects) {
  NibbleTables t{};
  for (const Rect &r : rects) {
    for (unsigned k = 0; k < 16; ++k) {
      if ((r.cols >> k) & 1u) {
        t.lo[k] = static_cast<std::uint8_t>(t.lo[k] | r.tag);
      }
      if ((r.rows >> k) & 1u) {
        t.hi[k] = static_cast<std::uint8_t>(t.hi[k] | r.tag);
      }
    }
  }
  return t;
}
```

`make_tables` 逐个矩形扫描 16 个 nibble。列 k 在矩形中时把标签或进 `lo[k]`，行 k 在矩形中时把标签或进 `hi[k]`。这正是 4.1 节"所有包含该列的矩形的标签之或"。函数不检查标签是否互不相同，注释说明了共用标签的后果。测试 `Ch04.SharedTagAddsCrossPoints` 把 `,` 与 `:` 的矩形都标为 1。此时标签 1 的行集合是 {2, 3}，列集合是 {A, C}，乘积有 4 个点。除 `0x2C` 与 `0x3A` 外，生成的表还会接受 `0x2A`（`*`）与 `0x3C`（`<`）这两个交叉点。

```cpp file=kernels.hpp
// 六种标点分成三个矩形：行 2 列 C（','），行 3 列 A（':'），行 {5,7} 列 {B,D}（'[' ']' '{' '}'）。
inline constexpr std::array<Rect, 3> structural_rects{{
    {nibble_set({2}), nibble_set({0xC}), 0x01},
    {nibble_set({3}), nibble_set({0xA}), 0x02},
    {nibble_set({5, 7}), nibble_set({0xB, 0xD}), 0x04},
}};
inline constexpr NibbleTables structural_tables = make_tables(structural_rects);

// 生成器的输出与 4.2 节手推的两张表相同。
static_assert(structural_tables.lo ==
              std::array<std::uint8_t, 16>{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 1, 4, 0, 0});
static_assert(structural_tables.hi ==
              std::array<std::uint8_t, 16>{0, 0, 1, 2, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0});
// 编译期穷举：两次查表与集合定义在全部 256 个字节上一致。
static_assert(tables_match(structural_tables, is_structural_scalar));
```

`structural_rects` 逐字抄录 4.2 节的矩形表。前两个 `static_assert` 把生成结果与手推的两张表逐项比较，第 10 到 13 项（A 到 D 列）是 2、4、1、4，第 2、3、5、7 项（行）是 1、2、4、4。第三个 `static_assert` 调用 `tables_match`，对 `x = 0..255` 比较 `lookup` 与 `is_structural_scalar`。三个断言都在编译期求值，任何一项不符都会让包含 `kernels.hpp` 的翻译单元编译失败。

我们把表放在 `constexpr` 生成器里，而不是在源码中直接写 32 个数。直接写数，读者只能相信这些数。生成器把表与它的来源（矩形列表）放在一起，`static_assert` 再把来源与集合定义对照。手推、生成和穷举三者一致，表才算推导完毕。

## 4.4 AVX-512：两次 `vpshufb`

本节把 `lookup` 搬到 64 个字节上。契约是：读 `p[0..63]`，返回位图（bitmap，每个位置一位的紧凑表示），bit i 为 1 当且仅当 `p[i]` 是结构标点。标量参考逐字节调用 `is_structural_scalar`：

```cpp file=scalar.cpp
std::uint64_t structural64_scalar(const std::uint8_t *p) {
  std::uint64_t m = 0;
  for (unsigned i = 0; i < 64; ++i) {
    m |= std::uint64_t{is_structural_scalar(p[i])} << i;
  }
  return m;
}
```

例如块的前 11 个字节是 `{"a":[1,2]}`，其余是空格。标点位于位置 0、4、5、7、9、10，位图是 `0x6B1`。测试 `Ch04.Structural64Example` 对每个实现检查这个值。

查表用 `_mm512_shuffle_epi8(table, idx)`（`vpshufb`）。它有两条规则：(i) 结果的第 i 个字节只从 i 所在的 128 位子块中选取，(ii) 若 `idx[i]` 的第 7 位为 1，结果为 0，否则取该子块的第 `idx[i] & 0x0F` 个字节。规则 (i) 意味着 64 字节寄存器中有四份独立的 16 项表，所以我们用 `_mm512_broadcast_i32x4` 把同一张表复制到四个子块。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) std::uint64_t
structural64_avx512(const std::uint8_t *p) {
  // vpshufb 只在每个 128 位子块内查表，所以把 16 项表复制到四个子块。
  const __m512i lo_table = _mm512_broadcast_i32x4(
      _mm_loadu_si128(reinterpret_cast<const __m128i *>(structural_tables.lo.data())));
  const __m512i hi_table = _mm512_broadcast_i32x4(
      _mm_loadu_si128(reinterpret_cast<const __m128i *>(structural_tables.hi.data())));
  const __m512i nibble = _mm512_set1_epi8(0x0F);
  const __m512i x = _mm512_loadu_si512(p);
  const __m512i lo = _mm512_and_si512(x, nibble);
  // 没有逐字节移位：16 位右移会把相邻字节的低 4 位移进本字节的高 4 位，AND 把它们清掉。
  const __m512i hi = _mm512_and_si512(_mm512_srli_epi16(x, 4), nibble);
  const __m512i lo_tags = _mm512_shuffle_epi8(lo_table, lo);
  const __m512i hi_tags = _mm512_shuffle_epi8(hi_table, hi);
  // vptestmb：(lo_tags & hi_tags) != 0 的 lane 置 1。
  return _mm512_test_epi8_mask(lo_tags, hi_tags);
}
```

函数先从 `structural_tables` 读出两张 16 字节的表并广播。`lo` 是每个字节的低 nibble，`hi` 是高 nibble。两次 `_mm512_shuffle_epi8` 分别得到每个字节的列标签与行标签。`_mm512_test_epi8_mask(a, b)`（`vptestmb`）对每个 lane 计算 `a & b` 是否非零，直接写进 `__mmask64`。

下表沿用 `{"a":[1,2]}` 的例子，逐 lane 列出前 8 个字节经过的中间值。`lo_tags` 一列是 `L[lo]`，`hi_tags` 一列是 `H[hi]`，表值取自 4.2 节。

| lane | 字节 | `lo` | `hi` | `lo_tags` | `hi_tags` | 按位与 | mask 位 |
|---|---|---|---|---|---|---|---|
| 0 | `{` `0x7B` | B | 7 | 4 | 4 | 4 | 1 |
| 1 | `"` `0x22` | 2 | 2 | 0 | 1 | 0 | 0 |
| 2 | `a` `0x61` | 1 | 6 | 0 | 0 | 0 | 0 |
| 3 | `"` `0x22` | 2 | 2 | 0 | 1 | 0 | 0 |
| 4 | `:` `0x3A` | A | 3 | 2 | 2 | 2 | 1 |
| 5 | `[` `0x5B` | B | 5 | 4 | 4 | 4 | 1 |
| 6 | `1` `0x31` | 1 | 3 | 0 | 2 | 0 | 0 |
| 7 | `,` `0x2C` | C | 2 | 1 | 1 | 1 | 1 |

从表中可以看出，`"` 与 `1` 只有一张表给出非零标签，按位与为 0。mask 的低 8 位从 lane 7 到 lane 0 读作 `1011 0001`，即 `0xB1`，与位图 `0x6B1` 的低 8 位相同。测试 `Ch04.LookupWalkthrough` 检查这张表的每一项。

另一种写法是先 `_mm512_and_si512` 再 `_mm512_cmpneq_epi8_mask`，结果相同，但多一条指令。

高 nibble 的提取需要两步，这是本章 x86 代码中最容易出错的地方。AVX-512 没有逐字节的移位指令，最小的移位粒度是 16 位。`_mm512_srli_epi16(x, 4)` 把每对相邻字节当作一个 16 位整数右移，高字节的低 4 位因此移进低字节的高 4 位。例如 `p[0] = 0x5B`、`p[1] = 0x7D` 组成小端 16 位数 `0x7D5B`，右移 4 位得 `0x07D5`。高字节 `0x07` 正确，低字节 `0xD5` 本应是 `0x05`。下图按位画出这个过程，左列是 `p[1]` 所在的高字节，右列是 `p[0]` 所在的低字节。

```
                     p[1]         p[0]
x（16 位 0x7D5B）    0111 1101    0101 1011
右移 4 位（0x07D5）  0000 0111    1101 0101
与 0x0F              0000 0111    0000 0101
```

右移之后，`p[0]` 的高 4 位 `1101` 来自 `p[1]` 的低 4 位，`p[1]` 的高 4 位由移入的 0 填充。与 `0x0F` 清掉每个字节的高 4 位，两个字节分别得到 7 与 5，也就是 `0x7D` 与 `0x5B` 的高 nibble。

`0xD5` 的第 7 位为 1，按规则 (ii) 查表结果为 0，`[` 会被漏判。与 `0x0F` 按位与之后查得 `H[5] = 4`，恢复正确。哪些位置、哪些相邻字节会触发这个错误，以及低 nibble 的 AND 为什么在本集合上可以省略，留作练习 `shift_mask`。我们仍保留低 nibble 的 `_mm512_and_si512(x, nibble)`，使这段代码对任意两张表都正确。

## 4.5 NEON：两次 `vqtbl1q_u8`

NEON 的 `vqtbl1q_u8(table, idx)`（`tbl`）在 16 字节表中查 16 个索引，索引大于等于 16 时结果为 0。它与 `vpshufb` 有两点不同：(i) 寄存器本身只有 16 字节，不需要复制表，(ii) 它用整个字节作索引，不只看低 4 位。第二点意味着低 nibble 必须先与 `0x0F` 相与，否则 `0x5B` 作为索引大于 15，结果为 0。

```cpp file=neon.cpp
// 一个 16 字节向量的分类结果：命中 lane 为 0xFF，其余为 0x00。
uint8x16_t structural16(uint8x16_t x, uint8x16_t lo_table, uint8x16_t hi_table) {
  const uint8x16_t lo = vandq_u8(x, vdupq_n_u8(0x0F));
  // vshrq_n_u8 逐字节移位，高 4 位补 0，结果已经是 0..15。
  const uint8x16_t hi = vshrq_n_u8(x, 4);
  // vtstq_u8：(a & b) != 0 的 lane 置 0xFF。
  return vtstq_u8(vqtbl1q_u8(lo_table, lo), vqtbl1q_u8(hi_table, hi));
}
```

高 nibble 的提取在 NEON 上只要一条指令。`vshrq_n_u8` 是逐字节的逻辑右移，每个字节的高 4 位补 0，`0x5B` 右移得 `0x05`，不会混入相邻字节。`vtstq_u8(a, b)` 与 `vptestmb` 做同一个判断，但结果是每 lane 8 位的 `0xFF` 或 `0x00`，留在向量中。

```cpp file=neon.cpp
std::uint64_t structural64_neon(const std::uint8_t *p) {
  const uint8x16_t lo_table = vld1q_u8(structural_tables.lo.data());
  const uint8x16_t hi_table = vld1q_u8(structural_tables.hi.data());
  return ch02::movemask64(structural16(vld1q_u8(p), lo_table, hi_table),
                          structural16(vld1q_u8(p + 16), lo_table, hi_table),
                          structural16(vld1q_u8(p + 32), lo_table, hi_table),
                          structural16(vld1q_u8(p + 48), lo_table, hi_table));
}
```

64 字节块分成四个 16 字节向量，各分类一次。第 2 章的 `ch02::movemask64` 把四个 `0xFF / 0x00` 向量合成一个 64 位位图，bit 16k+i 对应第 k 个向量的 lane i，也就是 `p[16k+i]`。两个 ISA 的 `structural64_*` 因此返回同一种位图，调用者不需要区分。

| | AVX-512BW | NEON |
|---|---|---|
| 查表指令 | `vpshufb`，每 128 位子块一张表 | `tbl`，一张表 |
| 越界索引 | 第 7 位为 1 时得 0，否则只看低 4 位 | 大于等于 16 时得 0 |
| 高 nibble | 16 位右移，再与 `0x0F` | 逐字节右移 |
| 低 nibble | 与 `0x0F`（本集合可省） | 与 `0x0F`（必须） |
| 判断与输出 | `vptestmb` 直接写 mask | `vtstq_u8` 写向量，再 `movemask64` |

从表中可以看出，在本集合上两个 ISA 必须做 AND 的位置恰好相反，原因都在查表与移位指令对索引的解释上。

## 4.6 与六次比较的取舍

对照方案是对六个字节各比较一次，再把结果或起来。它不需要表，正确性容易逐项检查。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) std::uint64_t
structural64_cmp_avx512(const std::uint8_t *p) {
  const __m512i x = _mm512_loadu_si512(p);
  const __mmask64 comma = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8(','));
  const __mmask64 colon = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8(':'));
  const __mmask64 lbracket = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('['));
  const __mmask64 rbracket = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8(']'));
  const __mmask64 lbrace = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('{'));
  const __mmask64 rbrace = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('}'));
  return comma | colon | lbracket | rbracket | lbrace | rbrace;
}
```

每次比较产生一个 `__mmask64`，五次或运算合成结果。NEON 版 `structural64_cmp_neon` 用 `vceqq_u8` 与 `vorrq_u8` 写成同样的形状。比较版的指令数随集合大小线性增长，查表版只要矩形数不超过 8，指令数就不变。两者谁更快取决于调用方式，我们只做定性讨论，第 9 章再测量两者占用的执行资源。

第一个因素是常量 load。在本机 GCC 14.2 `-O3` 生成的代码中，单独调用一次 `structural64_avx512` 要准备三个常量：两次从内存广播表（`vbroadcasti32x4`），一次广播 `0x0F`。比较版要准备六个广播常量，但它们来自立即数，不读内存。单次调用时，查表版的两次内存读取可能落在冷缓存上。

在循环中情况不同。`count_structural_avx512` 对每个整块调用 `structural64_avx512`，再用 popcount 累加：

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) std::size_t count_structural_avx512(Bytes in) {
  const std::size_t n = in.size();
  std::size_t count = 0;
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    count += static_cast<std::size_t>(std::popcount(structural64_avx512(in.data() + i)));
  }
  return count + count_structural_scalar(in.subspan(i));
}
```

两个函数有相同的 `target` 属性，GCC 把 `structural64_avx512` 内联进循环，并把三个常量提到循环外。我们检查了生成的汇编：循环体中每块是一次 load、一次 `vpsrlw`、两次 `vpandd`、两次 `vpshufb` 与一次 `vptestmb`，没有表的 load。尾部不足 64 字节时调用 `count_structural_scalar`。例如 `{"a":[1,2]}` 只有 11 个字节，整块循环一次也不执行，结果 6 全部来自标量路径。

第二个因素是输入长度。对短输入，每次调用都要重新 load 常量，查表版的两次内存读取无法分摊，比较版可能更快。对长循环，常量只 load 一次，每块的代价决定结果。查表版每块 6 条计算指令，比较版是 6 次比较与 5 次合并。两者的指令数接近，但查表版依赖 shuffle 执行端口，比较版依赖比较和 mask 运算，哪一种资源更紧张要看周围的代码。

第三个因素是复用。同一对 nibble 表可以用不同的标签位同时编码几个类别，一次查表就得到每个类别的结果。例如在结构标点的三个标签之外，再用 {2} × {0} 与 {0} × {9, A, D} 两个矩形表示 JSON 空白，五个标签仍在 8 位预算之内。比较版每增加一个类别，就要增加对应的比较。

## 4.7 两张表表达不了的集合

本节给出一个不能写成至多 8 个矩形之并的集合，说明 4.1 节的限制在简单集合上就会出现，并给出它的另一种解法。

考虑对角线集合 D = {`0x00`, `0x11`, `0x22`, ..., `0xFF`}，即网格中行号等于列号的 16 个点。假设某个矩形 R × C 同时包含两个对角点 (a, a) 与 (b, b)，a ≠ b。那么 a、b 都在 R 中，也都在 C 中，矩形也包含 (a, b)，而 (a, b) 不在 D 中。

例如同时覆盖 `0x11` 与 `0x22` 的矩形必然包含 `0x12` 与 `0x21`。所以每个矩形至多覆盖一个对角点，D 至少需要 16 个矩形，也就至少需要 16 个标签位。两张 8 位表的一次按位与只有 8 个标签位，无法表达 D。

D 有一个更直接的描述：高 nibble 等于低 nibble。一次 nibble 提取加一次字节比较就能判断它：

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) std::uint64_t diagonal64_avx512(const std::uint8_t *p) {
  const __m512i nibble = _mm512_set1_epi8(0x0F);
  const __m512i x = _mm512_loadu_si512(p);
  const __m512i lo = _mm512_and_si512(x, nibble);
  const __m512i hi = _mm512_and_si512(_mm512_srli_epi16(x, 4), nibble);
  return _mm512_cmpeq_epi8_mask(lo, hi);
}
```

`lo` 与 `hi` 的提取与 4.4 节相同，`_mm512_cmpeq_epi8_mask` 逐字节比较两者。`0x33` 的两个 nibble 都是 3，命中。`0x34` 的两个 nibble 是 3 与 4，不命中。NEON 版 `diagonal64_neon` 用 `vceqq_u8(vshrq_n_u8(x, 4), vandq_u8(x, vdupq_n_u8(0x0F)))` 做同样的判断。表分解失败时，集合往往有别的结构可用，例如范围、对称或位模式。设计分类器时先找这种结构，再决定是否查表。

## 测试

`test.cpp` 中每个测试遍历 `*_impls()`，把每个实现与标量参考对照。`structural64`、`diagonal64` 与练习 `whitespace64` 共用一个检查函数，它覆盖三类块：(i) 整块填同一个字节，对 256 个值各测一次，期望位图全 1 或全 0，(ii) 0 到 255 依次排成 4 个块，每个值出现在某个具体的 lane 上，(iii) 200 个随机块。

随机块的分布做了偏置：一半字节取自标点及其行列邻居（例如 `+`、`<`、`Z`、`|`），另一半是均匀随机字节。均匀随机字节中标点只占 6/256，很少出现两个标点相邻，而 4.4 节的移位错误恰好依赖相邻字节。

`HandDerivedLookups` 检查 4.2 节的数值，包括"只看行列会接受 16 个点"。`SharedTagAddsCrossPoints` 检查共用标签的后果。`CountStructuralLengths` 对长度 0 到 200 逐个比较 `count_structural`，覆盖整块前后的所有余数，另用 1000 个 `{` 检查每块位图全 1 的情形。`CountStructuralGuardPage` 把输入放在保护页之前，确认整块 load 不会越过第 n 个字节。

```sh
./build/release/labs/04_classification/ch04_test --gtest_filter='Ch04.*'
```

NEON 实现已在 qemu 下验证正确性。qemu 的运行时间不反映任何真实 CPU 的性能。

## 练习

#### 练习 `whitespace_table`（推荐）

在 `exercises.cpp` 中实现 `whitespace64_scalar`，以及 x86 上的 `whitespace64_avx512` 或 AArch64 上的 `whitespace64_neon`。契约与 `structural64` 相同：读 `p[0..63]`，返回 64 位位图，bit i 为 1 当且仅当 `p[i]` 属于集合。集合是 JSON 空白 {`0x20`, `0x09`, `0x0A`, `0x0D`}。这四个字节的低 nibble 是 0、9、A、D，互不相同。所以只需一张低 nibble 表：表项 `T[l]` 存放低 nibble 为 l 的那个空白字节，查表后与原字节比较，相等即命中。

动手前先回答两个问题。(i) 不对应空白字节的表项填什么值，才能保证不会与任何低 nibble 为 l 的字节相等。(ii) 查表索引直接用原字节还是先与 `0x0F` 相与，在 `vpshufb` 与 `tbl` 上答案是否相同（参考 4.5 节的对照表）。标量版本可以模拟同一张表，也可以直接比较四个值。完成后 `Ch04Exercise.Whitespace64` 会从 skipped 变为执行检查，它穷举 256 个字节值并对照随机块。

#### 练习 `design_your_own`（实践）

自选一个小集合，例如十六进制数字 `[0-9A-Fa-f]`，或 Base64 字母表 `[A-Za-z0-9+/]` 之外的字节。在网格上画出它，写出矩形分解与标签预算。若需要超过 8 个矩形，说明为什么，并找出集合的其他结构。最后在一个临时源文件中写出对应的 `std::array<Rect, N>`，用 `make_tables` 与 `tables_match` 写一个 `static_assert`，让编译器替你穷举。

#### 练习 `row_column`（思考）

4.2 节说，只分别判断"行出现过""列出现过"时会接受 16 个点，其中 10 个不是标点。写出这 10 个字节及其字符。再说明：给 `,` 和 `:` 各分配一个标签之后，为什么 `[ ] { }` 四个字节可以共用一个标签而不引入交叉点。

#### 练习 `shift_mask`（思考）

(i) 删掉 `structural64_avx512` 中高 nibble 的 `_mm512_and_si512`，哪些位置上的哪些字节会被误判，误判方向是漏判还是多判。用 `vpshufb` 的两条规则推出条件，再用 4.4 节的 `0x5B 0x7D` 验证。(ii) 删掉低 nibble 的 `_mm512_and_si512`，说明为什么在本集合上结果不变，以及集合包含哪类字节时结果会变。(iii) 在 NEON 版中删掉低 nibble 的 `vandq_u8`，会发生什么。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 广播常量 | `_mm512_set1_epi8` | `vdupq_n_u8` |
| 读 64 字节输入块 | `_mm512_loadu_si512` | 四次 `vld1q_u8` |
| 读 16 字节表 | `_mm_loadu_si128` | `vld1q_u8` |
| 复制到每个 128 位子块 | `_mm512_broadcast_i32x4` | 不需要 |
| 低 nibble | `_mm512_and_si512` | `vandq_u8` |
| 高 nibble | `_mm512_srli_epi16` + `_mm512_and_si512` | `vshrq_n_u8` |
| 16 项查表 | `_mm512_shuffle_epi8`（`vpshufb`） | `vqtbl1q_u8`（`tbl`） |
| 按位与后判断非零 | `_mm512_test_epi8_mask`（`vptestmb`） | `vtstq_u8` |
| 字节相等比较 | `_mm512_cmpeq_epi8_mask` | `vceqq_u8` |
| 结果合并 | `__mmask64` 上的 `\|` | `vorrq_u8` |
| 合成 64 位位图 | 比较结果已是 `__mmask64` | `ch02::movemask64`（第 2 章） |
| 位图计数 | `std::popcount` | `std::popcount` |

## 延伸阅读

- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html)：查 `_mm512_shuffle_epi8` 的伪代码，确认 128 位子块与第 7 位清零两条规则。
- [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：查 `vqtbl1q_u8` 对越界索引的定义，以及 `vtstq_u8` 的语义。
- Geoff Langdale, Daniel Lemire. [Parsing Gigabytes of JSON per Second](https://arxiv.org/abs/1902.08318). VLDB Journal, 2019：stage 1 用同样的 nibble 查表同时分类结构标点与空白。读它的表如何把两个类别编码在一个标签字节中。
- [simdjson](https://github.com/simdjson/simdjson)：各后端的 `json_character_block::classify` 是上述方法的生产实现，可以对照本章的两张表。
