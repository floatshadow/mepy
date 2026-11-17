# 第 18 章 · 整数压缩：让格式服务于解码

倒排索引、列存数据库和日志系统存放大量 uint32，其中多数值很小。整数压缩让小值占更少的字节，代价是解码时要先弄清每个值占几个字节、从哪里开始。本章说明这条"长度信息"放在哪里，决定了解码器能否用 SIMD 并行。我们实现 Stream VByte 格式的标量编码器、标量解码器，以及基于一条 16 字节 shuffle 的 SSSE3 与 NEON 解码器。

本章的中心是格式设计。同一组整数可以存成多种格式，有的格式让解码器每读一个字节都要做判断，有的格式让解码器每组只查一次表。比较两个解码器的速度时，要先确认它们解的是同一种格式。

先修：第 3 章（shuffle 与越界索引的置零约定）、第 5 章（查表 shuffle）、第 6 章（delta 解码与跨块 carry）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 格式契约、编译期生成的 shuffle 表与长度表、解码器声明和 `decode_impls()` |
| `scalar.cpp` | 编码器、标量解码器 |
| `x86.cpp` | SSSE3 解码器（`pshufb`） |
| `neon.cpp` | NEON 解码器（`TBL`） |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 穷举控制字节、往返、截断、容量与保护页测试 |
| `bench.cpp` | 两种数值分布下的解码基准 |

```sh
cmake --build --preset release && ./build/release/labs/18_integer_compression/ch18_test
./build/release/labs/18_integer_compression/ch18_bench
```

## 18.1 定宽 bit packing 与 delta 编码

最直接的压缩是定宽 bit packing：若一组整数都小于 2^b，就让每个值只占 b 位，首尾相接存放。取 b = 3，把 `[5, 3, 7, 1]` 从低位开始依次放入，值 i 占第 3i 到 3i + 2 位。字节 0 装下值 0、值 1 和值 2 的低两位，等于 `5 | 3 << 3 | 3 << 6 = 0xDD`。字节 1 装下值 2 的最高位和值 3，等于 `1 | 1 << 1 = 0x03`。4 个值从 16 字节缩成 2 字节。

解码要从字节中取出片段、移位、再用 mask 截取。值 2 跨越了字节边界：把两个字节读成 16 位小端数 `0x03DD`，右移 6 位得到 15，与 `0b111` 相与得到 7。测试 `Ch18.BitPackingExample` 核对这几个数。b 固定时，第 i 个值的起始位是 3i，所有移位量在编译期已知，SIMD 解码器可以为每个 lane 预备固定的 shuffle 与移位。b 随块变化时，常见做法是每块存一个 b，并为每个 b 准备一个专用解码函数。比较这类方案时，压缩率与解码速度要一起报告。只在全是小值的输入上测量，会同时高估压缩率与速度。

delta 编码先存首值，再存相邻差值。文档编号 `[100, 103, 104, 108]` 存成 `[100, 3, 1, 4]`，差值都小于 8，可以用 b = 3 打包，只有首值需要更宽的位置。解码出差值后还要做一次前缀和（prefix sum）才能恢复原值，这正是第 6 章的 `delta_decode`。输入分块传入时，上一块最后一个绝对值是下一块的 carry。

有的应用只需要差值，例如只统计间隔的分布，它们可以省掉前缀和。这样的解码器输出的东西不同，所以不能拿它的速度与输出绝对值的实现直接比较。

定宽格式要求一块内的值宽度相近，一个大值会让整块变宽。本章其余部分转向逐值变长的字节级格式，让每个值自己决定占几个字节。

## 18.2 格式：四个长度组成一个控制字节

字节级变长格式让每个值占 1 到 4 个字节。解码器需要知道每个值的长度，我们把长度单独存放：四个值为一组，每个长度减 1 后占 2 位，四个长度正好拼成一个控制字节。下面是本章的契约，它就是 Stream VByte 格式。

```cpp file=kernels.hpp
// ---- 格式 ----
// 四个 uint32 为一组。每个值存成 1..4 个小端有效字节，长度取能表示该值的最小字节数，
// 0 用 1 字节。每组一个控制字节，第 j 个值（j = 0..3）的 len - 1 放在 bit 2j..2j+1。
// 控制字节连续存成 controls，数据字节连续存成 data。最后不足四个的组中，
// 多余字段写 0、不写数据，count 决定有效个数。
struct Encoded {
  std::size_t count;
  std::vector<std::uint8_t> controls, data;
};
Encoded encode(std::span<const std::uint32_t> in);
```

`Encoded` 有两条字节流。`controls` 共有 `(count + 3) / 4` 个字节，`data` 的长度是各值字节数之和。末组的有效个数只能从 `count` 得出，因为长度字段的值 0 表示 1 字节，无法表示"此处无值"。

编码器是标量的。它逐组拼出控制字节，并把每个值的低字节先写入 `data`。

```cpp file=scalar.cpp
Encoded encode(std::span<const std::uint32_t> in) {
  Encoded out{in.size(), {}, {}};
  out.controls.reserve((in.size() + 3) / 4);
  out.data.reserve(in.size() * 4);
  for (std::size_t g = 0; g < in.size(); g += 4) {
    unsigned control = 0;
    for (unsigned j = 0; j < 4 && g + j < in.size(); ++j) {
      const std::uint32_t v = in[g + j];
      const unsigned len = byte_length(v);
      control |= (len - 1) << (2 * j);
      for (unsigned b = 0; b < len; ++b) {
        out.data.push_back(static_cast<std::uint8_t>(v >> (8 * b))); // 小端：低字节在前
      }
    }
    out.controls.push_back(static_cast<std::uint8_t>(control)); // 末组多余字段保持 0
  }
  return out;
}
```

`byte_length(v)` 按 2^8、2^16、2^24 三个界返回 1 到 4，例如 `byte_length(255) = 1`，`byte_length(256) = 2`。内层循环在 `g + j < in.size()` 不成立时提前结束，所以末组的多余字段保持为 0，也不写数据。`kernels.hpp` 中的 `field_length(c, j)` 做反方向的事：它取出控制字节 c 的第 j 个 2 位字段再加 1，即 `((c >> 2j) & 3) + 1`。解码器与两张表都用它读长度。

以 `[300, 7, 9, 0x01020304]` 为例。四个值的长度是 `[2, 1, 1, 4]`，字段 `len - 1` 是 `[1, 0, 0, 3]`。第一个字段放在最低两位，于是 control = 1 + 0·4 + 0·16 + 3·64 = 193，二进制 `11 00 00 01`。下图把这个字节按字段拆开。

```
bit       7 6 | 5 4 | 3 2 | 1 0
字段      值 3 | 值 2 | 值 1 | 值 0
193       1 1 | 0 0 | 0 0 | 0 1
len - 1    3  |  0  |  0  |  1
len        4  |  1  |  1  |  2
```

二进制按习惯从高位写到低位，所以字段在图中的顺序与值的顺序相反，值 0 在最右边。`field_length(193, 3)` 取 `(193 >> 6) & 3 = 3`，再加 1 得 4。

300 = `0x012C`，小端写成 `2C 01`。数据流因此是 `2C 01 07 09 04 03 02 01`，共 8 字节，加控制字节共 9 字节，原始表示要 16 字节。测试 `Ch18.ControlByteExample` 检查这组字节与各字段的长度。

末组的例子是 `[1, 256, 65536]`。长度 `[1, 2, 3]` 给出 control = 0 + 1·4 + 2·16 = 36，第四个字段写 0，数据是 `01 00 01 00 00 01`，共 6 字节。解码器只解前 3 个值，即使控制字节的高两位被改成别的值也不受影响，测试 `Ch18.PartialLastGroup` 检查这两点。

每值 2 位是这个格式的核心取舍。一组四个值至多占 16 字节，正好是一个 128 位寄存器，一条 16 字节 shuffle 就能解开一组。代价是每个值至少占 1 字节，再加 1/4 字节的控制信息，全是 0 的输入也要 1.25 字节每整数。

## 18.3 shuffle 表：每个控制字节一行

一个控制字节确定了一组的全部布局：四个值的源起点、各自长度，以及本组总共占用的字节数 C。解码一组就是把 C 个有效字节搬进四个 32 位槽，并把槽中多余的高字节置零。这个搬运是一次字节 shuffle，它的索引只取决于控制字节，所以可以为全部 256 个控制字节预先算好。

控制字节 193 的数据占源字节 0..7。源 `[0, 1]` 进入目标 word 0 的低两字节，源 `[2]` 进入 word 1，源 `[3]` 进入 word 2，源 `[4..7]` 进入 word 3。下表是它的 16 字节索引，`FF` 表示该目标字节置零。

| 目标字节 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 源索引 | 0 | 1 | FF | FF | 2 | FF | FF | FF | 3 | FF | FF | FF | 4 | 5 | 6 | 7 |

从表中可以读出两件事：(i) 有效索引从 0 递增到 C - 1 = 7，没有跳过任何源字节，(ii) 每个 word 的有效索引都在它的低端，小端解释下这些字节就是数值的低位。

置零的写法要同时适配两种指令。第 3 章的学习测试表明，`pshufb` 在索引字节最高位为 1 时输出 0，否则只看低 4 位。NEON 的 `TBL` 把整个索引字节与 16 比较，大于等于 16 时输出 0。`0x80` 与 `0xFF` 都同时满足这两条。我们选 `0xFF`，与第 5 章压缩表的哨兵一致。不能选的是 16 到 127 之间的值，例如 `0x10`：`TBL` 输出 0，`pshufb` 却取第 0 个字节。

两张表都在编译期生成。长度表存每个控制字节的 C，shuffle 表按上面的规则逐行填写。

```cpp file=kernels.hpp
constexpr std::array<ShuffleRow, 256> make_shuffle_table() {
  std::array<ShuffleRow, 256> table{};
  for (unsigned c = 0; c < 256; ++c) {
    unsigned offset = 0;
    for (unsigned j = 0; j < 4; ++j) {
      const unsigned len = field_length(c, j);
      for (unsigned b = 0; b < 4; ++b) {
        table[c][4 * j + b] = b < len ? static_cast<std::uint8_t>(offset + b) : 0xFF;
      }
      offset += len;
    }
  }
  return table;
}
inline constexpr std::array<std::uint8_t, 256> length_table = make_length_table();
inline constexpr std::array<ShuffleRow, 256> shuffle_table = make_shuffle_table();

// 长度 [2,1,1,4]：字段 [1,0,0,3]，control = 1 + 0*4 + 0*16 + 3*64 = 193。
static_assert(length_table[193] == 8);
static_assert(shuffle_table[193] ==
              ShuffleRow{0, 1, 0xFF, 0xFF, 2, 0xFF, 0xFF, 0xFF, 3, 0xFF, 0xFF, 0xFF, 4, 5, 6, 7});
```

外层循环遍历控制字节，`offset` 记录第 j 个值在本组数据中的起点。目标字节 `4j + b` 在 `b < len` 时取源字节 `offset + b`，否则取 `0xFF`。`make_length_table` 的结构相同，只累加四个长度。两张表共 256 × 16 + 256 = 4352 字节，`static_assert` 在编译期核对 193 这一行，写错任何一个索引都会编译失败。

我们选择编译期生成而不是手写常量表。4096 个索引手写容易出错，生成函数只有十几行，正确性可以从规则直接读出。测试 `Ch18.ShuffleTableModel` 另外用 `TBL` 语义的标量模型执行全部 256 行，与 `decode4_scalar` 对照。

## 18.4 原生解码：一组一次 shuffle

标量解码器是参考实现。它逐值读长度字段，逐字节拼出数值，并在每个值之前检查剩余数据是否足够。原生解码器复用它处理尾部，所以它被写成"从第 `group` 组、数据偏移 `offset` 继续"的形式。

```cpp file=scalar.cpp
bool decode_from_scalar(EncodedView in, std::size_t group, std::size_t offset,
                        std::span<std::uint32_t> out) {
  const std::size_t groups = (in.count + 3) / 4;
  for (std::size_t g = group; g < groups; ++g) {
    const unsigned control = in.controls[g];
    // 末组只解 count 决定的有效个数，多余字段不消耗数据。
    const std::size_t k = std::min<std::size_t>(4, in.count - 4 * g);
    for (unsigned j = 0; j < k; ++j) {
      const unsigned len = field_length(control, j);
      if (in.data.size() - offset < len) { // 不变量 offset <= data.size()，减法不回绕
        return false;
      }
      out[4 * g + j] = load_le(in.data.data() + offset, len);
      offset += len;
    }
  }
  return true;
}
```

外层循环从第 `group` 组走到最后一组。`k` 是本组的有效个数，完整组为 4，末组为 `count - 4g`，例如 `count = 7` 时第 1 组的 `k = 3`。内层对每个值先读长度，再检查从 `offset` 起是否还剩 `len` 个字节，`load_le(p, len)` 把 `p[0..len)` 按小端拼成一个 uint32。数据不足时返回 `false`，此时 `out` 中已写入的值没有意义。

解码器的参数是 `EncodedView`，它持有 `controls` 与 `data` 的只读视图，可以由 `Encoded` 隐式构造，所以 `decode_scalar(encode(v), out)` 照常可写。我们引入视图类型是为了测试：保护页测试要把 `data` 放在页尾，而 `std::vector` 的存储位置无法指定。各解码器先调用 `decode_fits`，检查 `controls` 至少有 `(count + 3) / 4` 个字节、`out` 至少有 `count` 个槽。

SSSE3 解码器每组做四件事：读控制字节，从 `data + offset` 读 16 字节，按 shuffle 表的一行重排，写出 4 个 uint32。`pshufb` 属于 SSSE3，不在 x86-64 基线（SSE2）之内，所以函数带 `target("ssse3")`。

```cpp file=x86.cpp
__attribute__((target("ssse3"))) bool decode_ssse3(EncodedView in, std::span<std::uint32_t> out) {
  if (!decode_fits(in, out)) {
    return false;
  }
  const std::uint8_t *data = in.data.data();
  const std::size_t size = in.data.size();
  const std::size_t full = in.count / 4; // 不足四个的末组留给标量
  std::size_t g = 0;
  std::size_t offset = 0;
  // 每组读 16 字节、只用 length_table[c] <= 16 字节，所以要求剩余数据至少 16 字节。
  // 这一条件同时保证本组数据不截断，循环内不再检查。
  for (; g < full && size - offset >= 16; ++g) {
    const std::uint8_t c = in.controls[g];
    const __m128i x = _mm_loadu_si128(reinterpret_cast<const __m128i *>(data + offset));
    const __m128i shuf =
        _mm_loadu_si128(reinterpret_cast<const __m128i *>(shuffle_table[c].data()));
    _mm_storeu_si128(reinterpret_cast<__m128i *>(out.data() + 4 * g), _mm_shuffle_epi8(x, shuf));
    offset += length_table[c]; // 跨组的循环携带依赖只有这一条加法
  }
  return decode_from_scalar(in, g, offset, out);
}
```

以 18.2 节的例子接一个后续组为例。`offset = 0` 时 `_mm_loadu_si128` 读入 `2C 01 07 09 04 03 02 01` 和后面 8 个属于下一组的字节。`_mm_shuffle_epi8(x, shuf)` 按 193 那一行重排，后 8 个字节没有被任何索引选中。结果的四个 32 位 lane 是 `0x0000012C`、`0x00000007`、`0x00000009`、`0x01020304`，即 300、7、9、0x01020304。然后 `offset` 增加 `length_table[193] = 8`，指向下一组的第一个数据字节。

循环条件 `size - offset >= 16` 是安全性的来源。每组只用 C ≤ 16 字节，却总是读 16 字节。数据流的最后几组若照样整块读取，就会越过 `data` 的末尾。条件满足时，读取的 16 字节全部落在 `data` 之内，本组的 C 个字节也一定存在，所以循环内不必再检查截断。

条件不满足时剩余数据不足 16 字节，每个完整组至少占 4 字节，所以交给标量的至多是 3 个完整组加一个末组。写出一侧没有越界问题：向量路径只处理 `g < count / 4` 的完整组，`out[4g..4g+4)` 都在 `out[0..count)` 之内。

尾部还有两种做法。一种是把剩余数据复制到 16 字节的局部缓冲再走向量路径。另一种是让格式规定 `data` 末尾必须带 16 字节 padding，这改变了契约。标量尾部至多处理 3 个完整组，我们选它，第 22 章再比较这几种尾部方案。

NEON 版本的结构相同，`vld1q_u8` 读 16 字节，`vqtbl1q_u8` 查表重排。

```cpp file=neon.cpp
  for (; g < full && size - offset >= 16; ++g) {
    const std::uint8_t c = in.controls[g];
    const uint8x16_t x = vld1q_u8(data + offset);
    // TBL 对 >= 16 的索引（表中的 0xFF）输出 0。小端下字节 4j..4j+3 就是第 j 个 uint32。
    const uint8x16_t y = vqtbl1q_u8(x, vld1q_u8(shuffle_table[c].data()));
    vst1q_u32(out.data() + 4 * g, vreinterpretq_u32_u8(y));
    offset += length_table[c];
  }
```

`vqtbl1q_u8(table, index)` 的第一个参数是被查的表，第二个是索引，与 `_mm_shuffle_epi8(a, b)` 的"数据在前、索引在后"顺序一致。`vreinterpretq_u32_u8` 只改变类型，不产生指令。AArch64 Linux 运行在小端模式，所以目标字节 `4j..4j+3` 就是第 j 个 uint32 从低到高的四个字节。

| | SSSE3 | NEON |
|---|---|---|
| 读 16 字节数据 | `_mm_loadu_si128` | `vld1q_u8` |
| 重排与置零 | `_mm_shuffle_epi8`，索引最高位为 1 时置零 | `vqtbl1q_u8`，索引 ≥ 16 时置零 |
| 写 4 个 uint32 | `_mm_storeu_si128` | `vst1q_u32` |
| 同一张表 `0xFF` | 最高位为 1 | 255 ≥ 16 |

这张表要看出的是：两种 ISA 用同一张 shuffle 表、同一个循环结构，差别只在置零规则，而 `0xFF` 同时满足两条规则。

`decode_impls()` 加入 SSSE3 实现前要做运行时检测。`kernels.hpp` 用 `cpu::ssse3()` 检测，它与 `cpu.hpp` 中其他检测一样基于 `__builtin_cpu_supports`。

本章没有写 AVX-512 版本。一个 512 位寄存器可以装四组，但四组的数据起点是 `offset`、`offset + C0`、`offset + C0 + C1`、`offset + C0 + C1 + C2`，要先算出这组前缀和，再把四段 16 字节分别装进四个 128 位子块，因为 `vpshufb` 只在子块内选字节。我们没有实现也没有测量这种做法。

## 18.5 为什么把控制字节单独存放

控制字节也可以和数据交错存放：每组先写一个控制字节，紧接着写本组的数据。Google 的 group varint 就采用这种布局。它与本章格式的字节总数完全相同，差别只在解码时的依赖。下面两段是伪代码。

```
// 交错格式：stream = c0 d0... c1 d1... c2 d2...
p = 0
for each group:
  c = stream[p]                      // load 地址依赖上一组的 c
  decode4(c, stream + p + 1)
  p = p + 1 + length_table[c]

// 分离格式：controls = c0 c1 c2 ...，data = d0... d1... d2...
offset = 0
for g = 0, 1, 2, ...:
  c = controls[g]                    // load 地址只依赖 g
  decode4(c, data + offset)
  offset = offset + length_table[c]
```

交错格式中，第 g + 1 个控制字节的地址取决于第 g 组占了多少数据。于是跨组的依赖链上每组有三步：load 控制字节，用它 load 长度表，再做一次加法，下一组的控制字节要等这三步完成才能读。

分离格式中，第 g 个控制字节在 `controls[g]`，地址只依赖循环计数。乱序执行的 CPU 可以提前 load 后面多组的控制字节，并提前查好它们的长度与 shuffle 行。跨组的依赖链只剩 `offset` 上的一次加法，正是 `decode_ssse3` 中注释标出的那一行。数据的 load 地址仍然依赖 `offset`，所以每组的数据要等上一组的加法完成后才能读。

在本机用 GCC 14.2 编译时，`decode_ssse3` 的主循环共 18 条指令，其中 `add %rdx,%rsi` 是唯一一条修改 `offset`（`%rsi`）的指令，`%rdx` 来自本组的长度表 load，而这个 load 只依赖本组的控制字节。

本章格式不兼容普通的 7-bit varint（LEB128）。LEB128 每个字节的低 7 位存数据，最高位是 continuation 位，为 1 表示后面还有字节。300 存成 `AC 02`。它没有单独的控制字节流，一个值在哪里结束要读到 continuation 位为 0 的字节才知道。两种格式按值的大小各有胜负：

| 值的范围 | LEB128 字节数 | Stream VByte 字节数（含 1/4 控制字节） |
|---|---|---|
| 0..127 | 1 | 1.25 |
| 128..255 | 2 | 1.25 |
| 256..16383 | 2 | 2.25 |
| 16384..65535 | 3 | 2.25 |
| 2^28..2^32 - 1 | 5 | 4.25 |

从表中可以读出一般规律：值的有效位数落在 (7k, 8k] 区间时（k = 1..4），Stream VByte 少用 0.75 字节，其余情况 LEB128 少用 0.25 字节。

如果协议已经规定了 LEB128，就不能换成本章的格式。SIMD 解码器只能从 continuation 位推出整数边界：例如先用 `_mm_movemask_epi8`（`pmovmskb`）取出 16 个字节的最高位，得到 continuation 位图，再以位图为下标查表得到 shuffle。这与本章的解码器是两件不同的事。比较整数压缩方案时，"更好的格式"与"同一格式更快的解码器"要分开报告。前者改变了存储的字节，需要所有读写方同时升级。后者只替换一个函数。

## 18.6 读得少，写得不少

压缩减少了读取的字节，没有减少写出的字节。每个恢复的 uint32 仍要写 4 字节，`decode_ssse3` 每组写满 16 字节。当压缩率很高时，解码器读入 1.25 字节每整数，写出 4 字节每整数，写出一侧可能先成为瓶颈。下游若还要再读一遍结果（例如做 delta 前缀和），这 4 字节还要再读写一次。

`bench.cpp` 在 n = 2^16 个整数上测量两种分布。small 中 7/8 的值是 1 字节，其余均匀取 2 到 4 字节长度。mixed 中长度在 1 到 4 中均匀选取。每种分布测标量与 SSSE3 解码，再测"SSSE3 解码后接第 6 章 `delta_decode`"的两遍组合，最后加一组参照：把 2^16 个未压缩的 uint32 用 `memcpy` 复制一遍。计数器 `bytes_per_int` 是压缩后的字节数（控制加数据）除以整数个数，`time_per_int` 是每个整数的耗时。

下表在本机 Intel Xeon Gold 5418Y（Sapphire Rapids）上测得，GCC 14.2 Release 构建，Google Benchmark 每组重复 10 次取中位数，进程用 `taskset` 绑定在一个核上。测量时机器上有其他负载，两轮测量的中位数相差不超过 3%，表中是第一轮的数字。输出缓冲 256 KiB，输入不到 200 KiB，工作集在 L2 之内。

| 基准 | bytes/int | ns/int |
|---|---|---|
| `decode/small/scalar` | 1.51 | 2.14 |
| `decode/small/ssse3` | 1.51 | 0.247 |
| `decode/mixed/scalar` | 2.75 | 7.49 |
| `decode/mixed/ssse3` | 2.75 | 0.242 |
| `decode_delta/small/ssse3` | 1.51 | 0.412 |
| `decode_delta/mixed/ssse3` | 2.75 | 0.422 |
| `copy_u32` | 4 | 0.111 |

表中有三个趋势。第一，SSSE3 解码的耗时与分布无关，small 与 mixed 都约 0.24 ns 每整数，因为它每组执行同一串指令。标量解码对分布敏感：small 上是 SSSE3 的 8.7 倍，mixed 上是 31 倍。`perf stat` 显示标量版本的分支误预测率在 small 上约 4%，在 mixed 上约 16%，内层按字节循环的退出位置随长度变化。

第二，接上 delta 前缀和之后每整数多出约 0.17 ns。两遍组合把 4 字节的输出再读写一遍，融合进解码循环可以省掉这一遍，这是练习 `decode_delta` 的内容。第三，单纯复制 4 字节每整数需要 0.111 ns，SSSE3 解码约是它的 2.2 倍。在这个工作集上解码还没有被写出带宽限制，但复制（读写各 4 字节每整数）的耗时已是解码耗时的 45%。工作集超出缓存后，这个比例会变化，本章没有测量。

## 测试

`test.cpp` 中每个测试遍历 `decode_impls()`，把每个解码器与已知的原始数组对照。

- `Ch18.BitPackingExample` 核对 18.1 节 b = 3 的打包与跨字节取值。
- `Ch18.ControlByteExample` 与 `Ch18.PartialLastGroup` 检查 18.2 节中手算的两组字节。后者还把末组控制字节的多余字段改成非零，确认解码器只看 `count`。
- `Ch18.ShuffleTableModel` 在任何平台上用标量模拟 shuffle，验证 256 行表与长度表。
- `Ch18.AllControlsBoundaryValues` 穷举 256 个控制字节，每个字段取该长度的最小或最大值（1 字节 0 与 255，2 字节 256 与 65535，3 字节 65536 与 2^24 - 1，4 字节 2^24 与 2^32 - 1），共四种组合：全最小、全最大、两种交替。它检查 `decode4_scalar` 的结果，以及少 1 字节时返回 `nullopt`。数据流另补 16 字节后再解一次，使原生实现对每个控制字节都走向量路径。
- `Ch18.RoundTrip` 取长度 0..70 与 100000，分布为均匀随机（几乎都是 4 字节）和小值为主，检查编码长度、解码结果与 `out[count..)` 的哨兵。
- `Ch18.TruncatedInput` 让 `data` 少 1 字节或 `controls` 少 1 字节，`Ch18.OutputCapacity` 让 `out` 少 1 个槽，都应返回 `false`。
- `Ch18.GuardPage` 让 `controls`、`data`、`out` 都贴着保护页，长度取 0..64 与 1000。把循环条件改成 `size - offset >= 8` 后，这个测试在 x86 上触发段错误，截断测试也失败。

ASan 检查对象边界，保护页检查真实的越页读取，两者互补。NEON 版本已在 qemu 下验证正确性（`make aarch64`）。

## 练习

#### 练习 `decode_delta`（推荐）

在 `exercises.cpp` 中实现 `decode_delta`：输入存的是差值，输出 `carry + d[0] + ... + d[i]`，返回最后一个输出值作为下一个 chunk 的 carry。加法按模 2^32 回绕，空输入返回 `carry`，失败条件与 `decode_*` 相同，失败时返回 `nullopt`。最简单的写法是先调用 `decode_impls().back()`，再对 `out.first(count)` 调用第 6 章的 `ch06::delta_decode_impls().back()`。例如差值 `[3, 1, 4]` 配 carry 100，输出 `[103, 104, 108]`，返回 108。

进一步可以把前缀和融合进解码循环：每次 shuffle 之后，对 4 个 uint32 lane 做第 6 章 6.1 节的 doubling，距离 1 与 2 两层，再加上广播的 carry，省掉 18.6 节中多出的那一遍。测试 `Ch18Exercise.DecodeDelta` 把一个递增序列切成长度 0、1、3、4、5、7 等 chunk，分别编码并传递 carry。第 23 章项目 B（23.3 节）会用到这个函数。

#### 练习 `varint_leb128`（实践）

实现 `leb128_encode` 与标量的 `leb128_decode`，契约见 `kernels.hpp`。`leb128_decode(in, out)` 从 `in` 的开头解出 `out.size()` 个值，返回消耗的字节数。第 5 个字节只能用低 4 位，超出 32 位、超过 5 字节或输入截断时要返回 `nullopt`。测试 `Ch18Exercise.Leb128` 检查 2^7、2^14、2^21、2^28 两侧的值、300 编成 `AC 02`、截断与两种非法的第 5 字节。完成后用 `bench.cpp` 的两种分布比较 LEB128 与 Stream VByte 的 bytes/int，并解释结果与 18.5 节表格的关系（提示：small 分布中的 1 字节值取 0..255）。最后说明 LEB128 的 SIMD 解码为什么更难：16 个字节中包含几个完整的整数、每个整数从哪里开始，都要先从 continuation 位推出来。

#### 练习 `control_stream`（思考）

控制字节单独存放去掉了哪一条依赖，又保留了哪一条？在 `decode_ssse3` 中指出对应的变量。再考虑输出位置 `4 * g` 和 `decode_delta` 中的 carry，它们是否也在保留之列。

#### 练习 `write_bandwidth`（思考）

为什么压缩数据的读取量较小，解码输出仍可能受写带宽限制？18.6 节用 `copy_u32` 作参照，但复制同时读 4 字节、写 4 字节，它的耗时包含读取，高估了单纯写出的代价。设计一个只测写出的参照基准，并说明工作集从 L2 增大到超出 LLC 时，你预期 `decode/small/ssse3` 与它的比例如何变化。

## 本章 intrinsic

| 操作 | x86（SSSE3） | NEON |
|---|---|---|
| 非对齐 16 字节读 | `_mm_loadu_si128` | `vld1q_u8` |
| 16 字节查表 shuffle，越界置零 | `_mm_shuffle_epi8`（`pshufb`） | `vqtbl1q_u8`（`TBL`） |
| 16 字节写 | `_mm_storeu_si128` | `vst1q_u32` |
| 改变向量类型 | 不需要（`__m128i` 不区分元素类型） | `vreinterpretq_u32_u8` |

## 延伸阅读

- Daniel Lemire, Nathan Kurz, Christoph Rupp, [Stream VByte: Faster Byte-Oriented Integer Compression](https://arxiv.org/abs/1709.08990)，Information Processing Letters 2018：本章格式的原始论文，其中把控制字节单独存放的格式与控制字节交错存放的 varint-GB 等格式做了比较。
- [lemire/streamvbyte](https://github.com/lemire/streamvbyte)：C 语言参考实现，包含编码器、SSSE3 与 NEON 解码器，以及带 delta 的变体。
- Jeff Plaisance, Nathan Kurz, Daniel Lemire, [Vectorized VByte Decoding](https://arxiv.org/abs/1503.07387)：在不改变 LEB128 格式的前提下用 SIMD 解码（Masked VByte），对应练习 `varint_leb128` 的最后一问。
- Daniel Lemire, Leonid Boytsov, [Decoding billions of integers per second through vectorization](https://arxiv.org/abs/1209.2137)：定宽 bit packing 的 SIMD 解码与 delta 编码，对应 18.1 节。
- [x86 指令参考：PSHUFB](https://www.felixcloutier.com/x86/pshufb)：Intel SDM 条目的网页版，伪代码中可以读到索引最高位置零的规则。
- [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：按名字查 `vqtbl1q_u8` 与 `vst1q_u32`。
