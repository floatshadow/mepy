# 第 17 章 · 位平面与 bitslicing

前面各章的 lane 都代表一个完整的数值：一个字节、一个 uint32 或一个 float。本章换一种表示。把 64 个输入字节看作 64 × 8 的比特矩阵并转置，得到 8 个 64 位整数，第 k 个整数收集全部 64 个字节的第 k 位。这 8 个整数称为位平面，每个平面的一位是一个 lane。在这种表示上，"字节等于 `'5'`"之类的谓词变成 8 个平面之间的 AND、OR 与 NOT，一次 64 位逻辑运算同时处理 64 个位置。这种做法称为 bitslicing。

本章构建 8 × 8 比特矩阵转置的参考实现与 SWAR 实现，把它扩到 64 字节块（标量、SWAR、AVX-512BW、GFNI、NEON 五个版本），在位平面上写字符类别的布尔网络，并处理尾部填充与 NOT 的交互。最后一节给出转换成本的摊销条件：转置要花时间，只有同一份位平面被足够多的谓词复用时才划算。

先修：第 2 章（mask 与位图，`movemask64`）、第 3 章（shuffle 与 `vpermb`）、第 6 章（位图上的块级状态）、第 7 章（布局转换的回本条件）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、位置约定、各实现的声明和 `*_impls()` 列表 |
| `scalar.cpp` | 8 × 8 转置的参考实现与 SWAR 实现、64 字节块的标量与 SWAR 位平面、谓词与尾部处理 |
| `x86.cpp` | AVX-512BW（`vptestmb`）与 GFNI（`gf2p8affineqb`）位平面 |
| `neon.cpp` | NEON 位平面，复用第 2 章的 `movemask64` |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 单 bit 测试、往返测试、全部 256 个常量的谓词测试、尾部与保护页测试 |
| `bench.cpp` | 各位平面实现的转换成本 |

```sh
cmake --build --preset release && ./build/release/labs/17_bitslicing/ch17_test
./build/release/labs/17_bitslicing/ch17_bench
```

## 17.1 转置比特矩阵

把 B 个输入字节排成 B 行，每行 8 列，第 i 行第 k 列是字节 i 的第 k 位。这是一个 B × 8 的比特矩阵。转置之后得到 8 行，每行 B 列，第 k 行记作 Bk，它的第 i 位是输入字节 i 的第 k 位。Bk 是一条长度为 B 的位流，也叫位平面（bit plane）。

以 B = 8、输入 `"01234567"` 为例。8 个字节是 `0x30..0x37`，它们的高 4 位都是 `0011`，低 4 位依次是 0..7。B0 收集各字节的最低位，序列为 0、1、0、1、0、1、0、1，按"位置 i 放在 bit i"写成整数是 `0xAA`。B1 的序列是 0、0、1、1、0、0、1、1，即 `0xCC`。B2 是 `0xF0`，B3 全 0，B4 与 B5 全 1，B6 与 B7 全 0。8 个平面依次为 `{0xAA, 0xCC, 0xF0, 0x00, 0xFF, 0xFF, 0x00, 0x00}`。下表画出这个 8 × 8 比特矩阵：

| 字节 i | 值 | k = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|---|
| 0 | `0x30` | 0 | 0 | 0 | 0 | 1 | 1 | 0 | 0 |
| 1 | `0x31` | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 |
| 2 | `0x32` | 0 | 1 | 0 | 0 | 1 | 1 | 0 | 0 |
| 3 | `0x33` | 1 | 1 | 0 | 0 | 1 | 1 | 0 | 0 |
| 4 | `0x34` | 0 | 0 | 1 | 0 | 1 | 1 | 0 | 0 |
| 5 | `0x35` | 1 | 0 | 1 | 0 | 1 | 1 | 0 | 0 |
| 6 | `0x36` | 0 | 1 | 1 | 0 | 1 | 1 | 0 | 0 |
| 7 | `0x37` | 1 | 1 | 1 | 0 | 1 | 1 | 0 | 0 |
| 平面 Bk | | `0xAA` | `0xCC` | `0xF0` | `0x00` | `0xFF` | `0xFF` | `0x00` | `0x00` |

每一行是一个字节，按位从低到高写，方向与通常的二进制书写相反。每一列从上往下读是平面 Bk 的 bit 0..7，最后一行是这一列拼成的整数。转置就是把"按行存放"改成"按列存放"。

这种表示的收益来自位运算的宽度。一条 64 位 AND 作用在 B = 64 的两个平面上，就同时回答了 64 个位置上的同一个布尔问题。成本来自转置本身。字节在内存中是按位置连续存放的，要得到平面必须把每个字节拆开，再把散落的位重新收集起来。17.2 至 17.4 节逐步实现这个转置，17.7 节讨论何时值得为它付出成本。

## 17.2 8 × 8 参考转置与位置约定

我们先写一个语义透明的参考实现，后面所有快速版本都与它对照。契约同时规定了位置约定：

```cpp file=kernels.hpp
// 输入字节 i 是矩阵的第 i 行，它的 bit k 是第 k 列。输出 out[k] 的 bit i 等于 in[i] 的 bit k。
// 位置约定：位平面的 bit i（最低位为 bit 0）对应最低地址起第 i 个输入字节。
```

```cpp file=scalar.cpp
Byte8 transpose8x8_scalar(Byte8 in) {
  Byte8 out{};
  for (unsigned i = 0; i < 8; ++i) {
    for (unsigned k = 0; k < 8; ++k) {
      out[k] = static_cast<std::uint8_t>(out[k] | (((in[i] >> k) & 1u) << i));
    }
  }
  return out;
}
```

双循环对 64 个 (i, k) 各做一次搬运：`(in[i] >> k) & 1` 取出第 i 个字节的第 k 位，左移 i 位后放进 `out[k]`。它需要 64 次移位、与和或，速度慢，但每一步都对应契约的一句话。对 `"01234567"`，它返回 17.1 节手算的 `{0xAA, 0xCC, 0xF0, 0x00, 0xFF, 0xFF, 0x00, 0x00}`，测试 `Ch17.TransposeDigitsExample` 检查这个值。

位置约定是本章最容易出错的地方。我们规定平面的 bit 0 对应最低地址的字节。把平面按二进制从左往右书写时，`0xAA` 写成 `10101010`，最左边一位是位置 7，最右边一位才是位置 0。书写顺序与内存顺序相反，若有人按书写顺序从左到右编位置，就会得到 `0x55`，整个平面左右镜像。第二个镜像来源是端序：17.3 节把 8 个字节读成一个 uint64，小端下字节 i 落在 bit 8i..8i+7，大端下顺序相反。`kernels.hpp` 用 `static_assert` 要求小端，x86-64 与 Linux 上的 AArch64 都满足。

镜像错误在对称输入上看不出来。全 0、全 1 或回文式的输入经过镜像后不变，测试照样通过。我们用单 bit 输入检查约定：令 `in[i] = 1 << k`、其余字节为 0，正确的转置只让 `out[k]` 的 bit i 为 1。i 与 k 各取 0..7，共 64 种情况。位置镜像会把 1 放到 bit 7 - i，平面编号镜像会把它放到 `out[7 - k]`，行列颠倒会把它放到 `out[i]` 的 bit k，每一种错误都在某个 (i, k) 上暴露。测试 `Ch17.TransposeSingleBit` 对每个实现检查这 64 种情况。

## 17.3 SWAR 转置：三步 delta-swap

参考实现逐位搬运。本节把 8 个字节装进一个 64 位整数，用三步整字运算完成转置。这是 SWAR（SIMD within a register）的标准做法，推导的出发点是位下标的二进制表示。

小端下第 i 行第 k 列位于 bit p = 8i + k。i 与 k 都属于 0..7，各占 3 位，所以 p 的 6 位二进制是 `i2 i1 i0 k2 k1 k0`。转置把 (i, k) 换到 (k, i)，也就是把 p 的高 3 位与低 3 位对调。这个对调可以拆成三次互换：i0 与 k0 互换，i1 与 k1 互换，i2 与 k2 互换。三次互换作用在 p 的不同二进制位上，彼此独立，顺序可以任意。

每一次互换都是一次 delta-swap。以 i0 与 k0 为例，只有 i0 ≠ k0 的位需要移动。i0 = 0、k0 = 1 的位移到 i0 = 1、k0 = 0，p 变化 +8 - 1 = +7。反方向的位变化 -7。所以第一步把"i0 = 0 且 k0 = 1"的位与它左边 7 位处的位互换。这些位位于偶数字节（i0 = 0）的奇数位（k0 = 1），mask 是每个偶数字节取 `0xAA`，即 `0x00AA00AA00AA00AA`。同理，i1 与 k1 互换的距离是 16 - 2 = 14，被选中的位在 i1 = 0 的字节（字节 0、1、4、5）的 k1 = 1 的位上（`0xCC`），mask 为 `0x0000CCCC0000CCCC`。i2 与 k2 互换的距离是 32 - 4 = 28，mask 选字节 0..3 的高 4 位，即 `0x00000000F0F0F0F0`。

```cpp file=scalar.cpp
// 把 x 中 mask 选中的位与它们左边 shift 位处的位互换。要求 mask 与 mask << shift 不相交。
constexpr std::uint64_t delta_swap(std::uint64_t x, std::uint64_t mask, unsigned shift) {
  const std::uint64_t t = (x ^ (x >> shift)) & mask;
  return x ^ t ^ (t << shift);
}

// 小端下 bit 8i + k 是第 i 行第 k 列，转置把它换到 bit 8k + i。
std::uint64_t transpose8x8_u64(std::uint64_t x) {
  x = delta_swap(x, 0x00AA00AA00AA00AA, 7);  // 2x2 子块内：(i, k) <-> (i + 1, k - 1)
  x = delta_swap(x, 0x0000CCCC0000CCCC, 14); // 4x4 子块内的 2x2 子块：(i, k) <-> (i + 2, k - 2)
  x = delta_swap(x, 0x00000000F0F0F0F0, 28); // 两个 4x4 子块：(i, k) <-> (i + 4, k - 4)
  return x;
}

Byte8 transpose8x8_swar(Byte8 in) {
  return std::bit_cast<Byte8>(transpose8x8_u64(std::bit_cast<std::uint64_t>(in)));
}
```

`delta_swap` 先算 `t`：被选中的位 j 上，`t` 的值是 bit j 与 bit j + shift 的异或，未选中的位为 0。异或值为 1 说明两位不同，需要交换。`x ^ t` 翻转 bit j，`x ^ (t << shift)` 翻转 bit j + shift，两位不同时翻转两者就是交换，两位相同时 `t` 为 0，什么都不变。整个交换只用 2 次移位、3 次异或和 1 次与，三步共 18 次整数运算。`std::bit_cast` 在 `Byte8` 与 uint64 之间搬运时保留内存中的字节顺序，所以 `in[i]` 正好落在 bit 8i..8i+7。

例如 x = `0x2` 只有 bit 1（第 0 行第 1 列），第一步的 mask 选中 bit 1。`t = (x ^ (x >> 7)) & mask = 0x2`，`x ^ t ^ (t << 7) = 0x100`，这个 1 移到了 bit 8，即第 1 行第 0 列。

三步也有矩阵上的读法。第一步把矩阵看作 4 × 4 个 2 × 2 子块，在每个子块内交换右上与左下两个元素。第二步把它看作 2 × 2 个 4 × 4 子块，在每个 4 × 4 子块内交换右上与左下两个 2 × 2 子块。第三步交换整个矩阵右上与左下两个 4 × 4 子块。这与分块矩阵的转置公式一致：转置 `[[P, Q], [R, S]]` 等于交换 Q 与 R 再转置每一块。

单个位在三步中的轨迹可以用位下标手算。第 3 行第 5 列位于 p = 29，二进制 `011 101`。第一步交换 i0 与 k0，这里 i0 = k0 = 1，它不移动。第二步交换 i1 与 k1，这里 i1 = 1、k1 = 0，它向下移 14 位到 p = 15，二进制 `001 111`。第三步交换 i2 与 k2，这里 i2 = 0、k2 = 1，它向上移 28 位到 p = 43，二进制 `101 011`，即第 5 行第 3 列。

对 `"01234567"` 跟踪中间值：

| 步骤 | x |
|---|---|
| 输入 | `0x3736353433323130` |
| 距离 7 | `0x333E303E33323032` |
| 距离 14 | `0x000FFCFA0000FCFA` |
| 距离 28 | `0x0000FFFF00F0CCAA` |

最后一行从低字节读起是 `AA CC F0 00 FF FF 00 00`，与参考实现的结果相同。十六进制的书写方向在这里再次与位置相反：最右边的 `AA` 是字节 0，也就是平面 B0。测试 `Ch17.TransposeRandomRoundTrip` 在 10000 个随机输入上比较两种实现，并检查转置两次回到原输入。

## 17.4 64 字节块的位平面

8 × 8 转置的输出平面只有 8 位。实际使用时我们希望一个平面装满一个通用寄存器，所以下面把块扩到 64 字节，得到 8 个 64 位平面。

```cpp file=kernels.hpp
// planes[k] 的 bit i 等于 p[i] 的 bit k。读 p[0..63]，调用者保证 64 个字节可读。
using Planes = std::array<std::uint64_t, 8>;
```

参考实现 `bitplanes64_scalar` 与 17.2 节的双循环相同，只是 i 的范围变为 0..63，此处不再列出。SWAR 版本 `bitplanes64_swar` 把 64 字节分成 8 组，每组做一次 `transpose8x8_u64`，转置结果的字节 k 是平面 k 在位置 8q..8q+7 上的 8 位，再把它放到平面 k 的 bit 8q..8q+7。后一步要对 64 个字节逐个移位、或，占了 SWAR 版本的大部分时间。

AVX-512BW 有一条指令直接产生一个平面。`_mm512_test_epi8_mask(x, y)` 对应 `vptestmb`，它对 64 个字节分别计算 `x[i] & y[i]`，结果非零的位置在 mask 中置 1。令 y 的每个字节都是 `1 << k`，得到的 `__mmask64` 的 bit i 就是 `x[i]` 的 bit k，也就是平面 k。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) Planes bitplanes64_avx512(const std::uint8_t *p) {
  const __m512i x = _mm512_loadu_si512(p);
  Planes planes;
  for (unsigned k = 0; k < 8; ++k) {
    // vptestmb：(x[i] & (1 << k)) != 0 的 lane i 在 mask 中置 1，这个 mask 就是平面 k。
    const __m512i bit = _mm512_set1_epi8(static_cast<char>(1u << k));
    planes[k] = _cvtmask64_u64(_mm512_test_epi8_mask(x, bit));
  }
  return planes;
}
```

函数读一次 64 字节，之后执行 8 次 `vptestmb`，每次配一个广播常量。`_cvtmask64_u64` 把 mask 寄存器的值搬进通用寄存器或内存。AVX-512 的 mask 本来就是"每个字节一位"的位图，所以这个版本不需要任何位级推导，位置约定由 mask 的定义保证：bit i 对应第 i 个字节。

第二个 x86 版本用 GFNI。`_mm512_gf2p8affine_epi64_epi8(x, A, b)` 对应 `vgf2p8affineqb`，它把 A 的每个 64 位 lane 看作 GF(2) 上的 8 × 8 比特矩阵，用它变换 x 中同一 lane 的 8 个字节。按 Intel 的定义，结果字节 j 的 bit i 是 `parity(A.byte[7 - i] & x.byte[j]) ^ b.bit[i]`。通常的用法是把常量放在 A、数据放在 x，逐字节做位变换。我们反过来用：数据放在 A，x 放常量 `sel`，它的字节 j 是 `1 << j`。此时 `parity(A.byte[7 - i] & (1 << j))` 就是 `A.byte[7 - i]` 的 bit j，一条指令在每个 64 位 lane 内完成了一次 8 × 8 转置。intrinsic 的第一个参数是 x，所以下面的代码写作 `_mm512_gf2p8affine_epi64_epi8(sel, r, 0)`，常量在前，数据在后。

公式中的下标是 7 - i，结果因此带一个行镜像。我们先用 `vpshufb` 把每个 lane 内的 8 个字节倒序，抵消这个镜像。转置之后，lane q 的字节 k 是平面 k 在位置 8q..8q+7 上的 8 位。最后一步用第 3 章的 `vpermb` 把 lane q 的字节 k 搬到字节 8k + q，于是第 k 个 64 位 lane 就是完整的平面 k。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw,avx512vbmi,gfni"))) Planes
bitplanes64_gfni(const std::uint8_t *p) {
  const __m512i x = _mm512_loadu_si512(p);
  // 每个 64 位 lane 内把 8 个字节倒序：r 的字节 m 是 x 的字节 7 - m。
  const __m512i reverse = _mm512_set_epi64(
      0x08090A0B0C0D0E0F, 0x0001020304050607, 0x08090A0B0C0D0E0F, 0x0001020304050607,
      0x08090A0B0C0D0E0F, 0x0001020304050607, 0x08090A0B0C0D0E0F, 0x0001020304050607);
  const __m512i r = _mm512_shuffle_epi8(x, reverse);
  // gf2p8affineqb 以 r 的每个 64 位 lane 为矩阵：结果字节 j 的 bit i 是
  // parity(r.byte[7 - i] & sel.byte[j])。sel.byte[j] = 1 << j，于是它等于 x.byte[i] 的 bit j。
  const __m512i sel = _mm512_set1_epi64(0x8040201008040201);
  const __m512i t = _mm512_gf2p8affine_epi64_epi8(sel, r, 0);
  // 此时 lane q 的字节 k 是平面 k 在位置 8q..8q+7 上的 8 位。vpermb 把它搬到字节 8k + q。
  const __m512i gather = _mm512_set_epi64(
      0x3F372F271F170F07, 0x3E362E261E160E06, 0x3D352D251D150D05, 0x3C342C241C140C04,
      0x3B332B231B130B03, 0x3A322A221A120A02, 0x3931292119110901, 0x3830282018100800);
  Planes planes;
  _mm512_storeu_si512(planes.data(), _mm512_permutexvar_epi8(gather, t));
  return planes;
}
```

`vpshufb` 只在 128 位子块内选字节，这里的倒序不跨 64 位 lane，所以子块限制不起作用。`reverse` 的低 64 位 `0x0001020304050607` 从低字节读起是下标 7、6、……、0。`gather` 的第 k 个 64 位 lane 从低字节读起是 k、8 + k、……、56 + k，例如 lane 0 是 `0x3830282018100800`，即下标 0、8、16、……、56。`vpermb` 属于 AVX512_VBMI，所以 `bitplanes64_impls()` 在 `cpu::gfni()` 与 `cpu::avx512vbmi()` 都为真时才加入这个版本。编译后整个函数是 1 次读、`vpshufb`、`vgf2p8affineqb`、`vpermb` 和 1 次写，另有三个常量的读取，其中 `reverse` 直接作为 `vpshufb` 的内存操作数。

以 lane 0 装着 `"01234567"` 为例跟踪前两步。`vpshufb` 之后 r 的 lane 0 从低字节读起是 `"76543210"`。`vgf2p8affineqb` 之后 t 的 lane 0 从低字节读起是 `AA CC F0 00 FF FF 00 00`，正是 17.1 节的 8 个平面。若省掉倒序、直接以 x 为矩阵，得到的是 `55 33 0F 00 FF FF 00 00`，每个字节内的位顺序左右颠倒，`0xAA` 变成 `0x55`。这就是 17.2 节所说的位置镜像，`Ch17.Bitplanes64SingleBit` 会在这种实现上失败。

AVX512_BITALG 中的 `_mm512_bitshuffle_epi64_mask` 提供第三种做法。它从每个 64 位 lane 中按控制字节选位，控制字节取 k、8 + k、……、56 + k 时，一条指令就得到平面 k，与 `vptestmb` 版本一样每个平面一条指令。`cpu.hpp` 目前没有 BITALG 的检测函数，本章不实现这个版本。

NEON 没有直接产生位图的比较。我们用 4 个 16 字节向量装下 64 字节，对每个 k 用 `vtstq_u8` 测试第 k 位，得到每个字节 0xFF 或 0x00 的向量，再用第 2 章的 `movemask64` 合成 64 位位图。`movemask64` 把第 v 个向量的 lane i 放在 bit 16v + i，正好是位置 16v + i。

```cpp file=neon.cpp
Planes bitplanes64_neon(const std::uint8_t *p) {
  const uint8x16_t a = vld1q_u8(p);
  const uint8x16_t b = vld1q_u8(p + 16);
  const uint8x16_t c = vld1q_u8(p + 32);
  const uint8x16_t d = vld1q_u8(p + 48);
  Planes planes;
  for (unsigned k = 0; k < 8; ++k) {
    // vtstq_u8：(x[i] & (1 << k)) != 0 的 lane 置 0xFF。movemask64 把 4 个向量压成 64 位。
    const uint8x16_t bit = vdupq_n_u8(static_cast<std::uint8_t>(1u << k));
    planes[k] = ch02::movemask64(vtstq_u8(a, bit), vtstq_u8(b, bit), vtstq_u8(c, bit),
                                 vtstq_u8(d, bit));
  }
  return planes;
}
```

每个平面需要 4 次 `vtstq_u8` 和一次 `movemask64`（4 次与、4 次 `vpaddq_u8`、1 次取 lane），按源码计数 8 个平面共约 100 条指令。NEON 版本已在 qemu 下验证正确性，本章不给它的性能结论。

我们在本机测量了各版本把 4096 字节（64 块）转成位平面的时间。条件：Intel Xeon Gold 5418Y（Sapphire Rapids），GCC 14.2，Release（`-O3`），Google Benchmark 每项重复 10 次取 CPU 时间的中位数，进程用 `taskset` 绑定在一个核上。测量时机器上有其他负载（load average 约 8 至 9，共 96 个逻辑 CPU），CPU 频率调节未关闭。在三个不同的核上各测一次，中位数相差不到 3%。

| 实现 | 4096 字节 | 每块 | 相对 `gfni` |
|---|---|---|---|
| `scalar` | 23400 ns | 366 ns | 146 |
| `swar` | 3530 ns | 55 ns | 22 |
| `avx512` | 756 ns | 11.8 ns | 4.7 |
| `gfni` | 160 ns | 2.5 ns | 1 |

表中要看的是数量级。逐位的参考实现比 `avx512` 慢约 31 倍，比 `gfni` 慢约 146 倍，GFNI 版本又比 8 次 `vptestmb` 快约 4.7 倍。17.7 节的成本模型中的 C 取决于选用哪个版本。

逆转换 `from_bitplanes64_scalar` 是同一个双循环的反向：`out[i]` 的 bit k 取自 `planes[k]` 的 bit i。

```cpp file=scalar.cpp
void from_bitplanes64_scalar(const Planes &planes, std::uint8_t *out) {
  for (unsigned i = 0; i < 64; ++i) {
    unsigned x = 0;
    for (unsigned k = 0; k < 8; ++k) {
      x |= static_cast<unsigned>((planes[k] >> i) & 1) << k;
    }
    out[i] = static_cast<std::uint8_t>(x);
  }
}
```

位平面上的计算若要产出字节（例如把选中的字节改写），最后要经过这一步。它的成本与正向转置同级，在成本模型中要另算。练习 `transpose_inverse` 要求写出它的原生版本。

## 17.5 位平面上的谓词

在位平面上，任何"位置 i 的字节满足某条件"的谓词都是 8 个平面的布尔函数，逐位计算。最简单的是等于常量 c：位置 i 的字节等于 c，当且仅当 8 个位都与 c 相同。c 的第 k 位为 1 时要求 Bk 的 bit i 为 1，为 0 时要求 ~Bk 的 bit i 为 1。

```cpp file=scalar.cpp
std::uint64_t eq_const_planes(const Planes &b, std::uint8_t c) {
  std::uint64_t m = ~std::uint64_t{0};
  for (unsigned k = 0; k < 8; ++k) {
    m &= ((c >> k) & 1u) ? b[k] : ~b[k];
  }
  return m;
}
```

`m` 从全 1 开始，每轮与一个平面或它的补相与。8 轮之后，`m` 的 bit i 为 1 当且仅当位置 i 的 8 个位都与 c 一致。以 17.1 节 `"01234567"` 的 8 位平面和 c = `'5'` = `0x35` = `0b00110101` 为例：8 个因子依次是 B0 = `0xAA`、~B1 = `0x33`、B2 = `0xF0`、~B3 = `0xFF`、B4 = `0xFF`、B5 = `0xFF`、~B6 = `0xFF`、~B7 = `0xFF`。前两项相与得 `0x22`，再与 `0xF0` 得 `0x20`，其余因子全 1，结果是 `0x20`，只有位置 5 命中。测试 `Ch17.EqConstDigitsExample` 检查这个例子，`Ch17.EqConstAllValues` 对全部 256 个 c 与逐字节比较对照。

字符类别是多个常量的 OR。直接写成 `eq_const` 的 OR 会重复计算许多中间项，化简成布尔网络后运算数会减少。下面以 ASCII 数字 `'0'..'9'`（`0x30..0x39`）为例，按二元运算（AND、OR）计数，NOT 不计。

逐个常量比较再 OR：10 个常量各需 7 次 AND，再加 9 次 OR，共 79 次。10 个常量的高 4 位都是 `0011`，对应因子 ~B7、~B6、B5、B4 的 AND 可以只算一次，得到 H（3 次 AND）。每个常量剩下低 4 位的 4 个因子（3 次 AND）再与 H 相与（1 次），10 个常量共 40 次，加上 9 次 OR，总计 52 次。

共享高 4 位之后，低 4 位的 10 个模式还能合并。0..7 的 bit 3 为 0，8 与 9 的 bit 3 为 1 且 bit 2、bit 1 为 0，所以"低 4 位 <= 9"等于 ~B3 | (~B2 & ~B1)，也等于 ~(B3 & (B2 | B1))。

```cpp file=scalar.cpp
std::uint64_t is_digit_planes(const Planes &b) {
  // 高 nibble 为 0011。
  const std::uint64_t hi3 = ~(b[7] | b[6]) & b[5] & b[4];
  // 低 nibble <= 9：0..7 的 bit 3 为 0，8 与 9 的 bit 3 为 1 且 bit 2、bit 1 为 0。
  const std::uint64_t le9 = ~(b[3] & (b[2] | b[1]));
  return hi3 & le9;
}
```

`hi3` 用 1 次 OR、2 次 AND，`le9` 用 1 次 OR、1 次 AND，最后 1 次 AND，共 6 次二元运算和 2 次 NOT。x86 BMI1 的 `andn` 与 NEON 的 `vbicq_u8` 计算 `a & ~b`，两个 NOT 可以并入相邻的 AND。检查 `'A'` = `0x41`：高 4 位 `0100` 使 `hi3` 为 0。检查 `':'` = `0x3A`：`hi3` 为 1，低 4 位 `1010` 的 B3 与 B1 都为 1，`le9` 为 0。

多个类别之间也能共享中间项。大写字母 `0x41..0x5A` 与小写字母 `0x61..0x7A` 只差 bit 5：两者都要求 ~B7 & B6，高 4 位的低位 B4 为 0 时低 4 位取 1..F，B4 为 1 时取 0..A。我们把与 bit 5 无关的部分算成 `letter`，两个类别各再与一次 ~B5 或 B5。

```cpp file=scalar.cpp
Classes ascii_classes_planes(const Planes &b) {
  const std::uint64_t le9 = ~(b[3] & (b[2] | b[1]));
  const std::uint64_t digit = ~(b[7] | b[6]) & b[5] & b[4] & le9;
  // 大小写字母只差 bit 5：高 nibble 4 / 6 配低 nibble 1..F，5 / 7 配 0..A。
  const std::uint64_t nonzero = b[3] | b[2] | b[1] | b[0];
  const std::uint64_t le10 = ~(b[3] & (b[2] | (b[1] & b[0])));
  const std::uint64_t letter = ~b[7] & b[6] & ((~b[4] & nonzero) | (b[4] & le10));
  return {digit, letter & ~b[5], letter & b[5]};
}
```

`nonzero` 是"低 4 位不为 0"，3 次 OR。`le10` 是"低 4 位 <= 0xA"：大于 0xA 的低 4 位是 `1011` 或 `11xx`，即 B3 & (B2 | (B1 & B0))，取补即可，3 次二元运算。`letter` 再用 5 次二元运算组合，共 11 次。两个类别各自独立计算需要 2 × 12 = 24 次，共享 `letter` 之后是 11 + 2 = 13 次。测试 `Ch17.AsciiClasses` 在 0..255 全部字节和随机块上检查三个类别。

## 17.6 尾部、NOT 与 valid mask

输入长度不是 64 的倍数时，最后一块不足 64 字节。本章的做法是把它复制进填零的 64 字节缓冲区，再按整块转置。这样做不会越过输入末尾读，代价是填充位置在每个平面中都是 0。

```cpp file=scalar.cpp
Planes load_planes(const std::uint8_t *p, std::size_t n, PlanesFn *to_planes) {
  if (n >= 64) {
    return to_planes(p);
  }
  std::array<std::uint8_t, 64> buf{}; // 填充字节为 0x00
  std::copy_n(p, n, buf.begin());
  return to_planes(buf.data());
}
```

平面中的 0 在 NOT 之后变成 1。填充位置在全部 8 个平面中都是 0，所以 ~Bk 在填充位置全是 1，任何只由 ~Bk 构成的公式都会在填充位置给出 1。`eq_const(c = 0x00)` 正是 8 个 ~Bk 的 AND。补集类别同样受影响，"不是数字"写成 `~is_digit_planes(b)`，填充位置的字节 0x00 不是数字，于是全部被标成 1。

测试 `Ch17.TailNeedsValidMask` 演示了这个错误。输入是 3 个字节 `"ab0"`，有效位置是 0..2。不加约束时，`eq_const_planes(planes, 0x00)` 返回 `~0b111`，位置 3..63 共 61 个假阳性，而输入中没有 0x00。`~is_digit_planes(planes)` 返回 `~0b100`，同样在 61 个填充位置为 1。两者与 `valid_mask(3) = 0b111` 相与之后分别是 0 与 `0b011`，这才是正确答案。c 至少有一位为 1 时，`eq_const` 的公式包含某个 Bk，它在填充位置为 0，所以这类常量碰巧不受影响。依赖"碰巧"不可靠，我们的规则是每个输出位图都与 valid mask 相与。

```cpp file=scalar.cpp
void eq_const_bitmap(Bytes in, std::uint8_t c, std::span<std::uint64_t> out, PlanesFn *to_planes) {
  for (std::size_t i = 0, w = 0; i < in.size(); i += 64, ++w) {
    const std::size_t n = std::min<std::size_t>(64, in.size() - i);
    const Planes planes = load_planes(in.data() + i, n, to_planes);
    // c 的某一位为 0 时公式取 ~B[k]，填充位置在那里是 1，所以必须与 valid_mask 相与。
    out[w] = eq_const_planes(planes, c) & valid_mask(n);
  }
}
```

整块的 `valid_mask(64)` 是全 1，相与不改变结果，所以循环不必区分整块与尾部。`valid_mask` 对 n = 64 单独返回全 1，因为 `1 << 64` 在 C++ 中是未定义行为，第 6 章的 `prefix_xor_block` 讨论过同一问题。

填充位置还会污染跨块状态。练习 `planes_shift_and` 中的两字符匹配要把"上一块最后一个位置是否等于 first"传给下一块。若这个 carry 取自 bit 63，而最后一块只有 n < 64 个有效字节，carry 读到的是填充位置。first = 0x00 时填充位置恰好全部命中，carry 就凭空变成 1。正确的 carry 取自 bit n - 1，并且来自已经与 valid mask 相与的位图。

## 17.7 表示转换必须摊销

bitslicing 改变的是表示，输入的信息量没有变。设把一块转成位平面的成本为 C，字节表示上每个谓词的成本为 A，位平面上每个谓词的成本为 B。K 个谓词时，位平面方案的总成本是 C + K·B，字节方案是 K·A。位平面方案更便宜当且仅当 C + K·B < K·A，即 K > C / (A - B)，前提是 A > B。这与第 7 章布局转换的回本条件同形。例如取假设的数值 C = 12、A = 3、B = 1（同一时间单位），K > 12 / 2 = 6，至少要 7 个谓词才回本。A <= B 时，任何 K 都不能回本。

本章的实现属于 A <= B 的情形，下面按指令条数说明。在 AVX-512 上，字节表示的 `eq_const` 是一次 `vpcmpeqb`，直接得到 64 个位置的 `__mmask64`。位平面上的 `eq_const` 要在 64 位整数上做 7 次 AND 和若干次 NOT，得到的同样是 64 个位置的位图。数字类别的情况相同：第 1 章的范围判断在字节表示上用一次减法和一次无符号比较，位平面上要 6 次二元运算。我们的平面放在 64 位通用寄存器中，一次运算只覆盖 64 个位置，而一条 512 位字节指令也覆盖 64 个位置，后者每条指令的工作量不比前者少。

位平面在两类条件下有优势。第一，平面放进宽向量寄存器。8 个 zmm 寄存器可以装下 512 个位置的 8 个平面，`vpternlogq` 能计算任意三输入布尔函数，8 个因子的 AND 只要 4 条。同样 512 个位置在字节表示上要 8 次 `vpcmpeqb`。这时 B 可能小于 A，代价是转置 512 字节的成本 C 更高。我们只做了这个指令计数，没有实现和测量它。第二，计算沿位置方向传播。两字符匹配要把一个位图左移一位，位平面上这是一次整数移位加跨块 carry。Parabix（一个在位平面上做文本处理的框架）的 MatchStar 用一次整数加法让进位沿一串连续命中的位置传播，字节表示上没有对应的单条运算。

C 的大小取决于实现。17.4 节的测量中，GFNI 版本每块 2.5 ns，`vptestmb` 版本每块 11.8 ns，C 相差约 4.7 倍，回本所需的 K 也随之变化。若计算的结果要回到字节表示，逆转换的成本也要计入 C。练习 `predicate_breakeven` 要求测出 A 与 B，再用这个公式算出回本的 K。

## 测试

测试分四组，覆盖位置约定、转换实现的一致性、谓词与尾部。

(i) 位置约定。`TransposeSingleBit` 与 `Bitplanes64SingleBit` 让每个输入只置一个 bit，分别检查 8 × 8 的 64 种情况与 64 字节块的 512 种情况。17.2 节说明了为什么这组测试能发现镜像错误。`TransposeDigitsExample` 检查正文的手算例子。

(ii) 实现一致性。`TransposeRandomRoundTrip` 用 10000 个随机 8 字节输入比较 SWAR 与参考实现，并检查转置两次回到原输入。`Bitplanes64MatchesScalarAndRoundTrips` 用全 0、全 0xFF、0..255 依次排成的 4 块、100 个随机块和 256 种"整块同一字节"把每个实现与标量参考对照，再用 `from_bitplanes64_scalar` 检查往返。

(iii) 谓词。`EqConstDigitsExample` 检查 17.5 节的手算例子。`EqConstAllValues` 对上述样本块和全部 256 个 c 对照逐字节比较。`AsciiClasses` 检查 `is_digit_planes` 与三个类别。

(iv) 尾部。`TailNeedsValidMask` 断言不加 valid mask 时的 61 个假阳性确实出现，加上之后结果正确。`EqConstBitmapLengths` 在长度 0、1、2、63、64、65、127、128、129、1000 和 c = 0x00、`'a'`、0xFF 下检查 `eq_const_bitmap`，输入每 3 个字节放一个 0x00，并检查契约之外的输出字没有被写。`EqConstBitmapGuardPage` 把输入放在保护页之前，确认尾部的复制不越界。

```sh
./build/release/labs/17_bitslicing/ch17_test --gtest_filter='Ch17.*'
```

## 练习

#### 练习 `transpose_inverse`（推荐）

在 `exercises.cpp` 中实现 `transpose8x8_inverse_swar`，以及本机对应的 `from_bitplanes64_avx512` 或 `from_bitplanes64_neon`。前者只需一行。先用 17.3 节位下标 `i2 i1 i0 k2 k1 k0` 的写法说明 8 × 8 比特转置为什么是自身的逆，再说明 `delta_swap` 为什么是自身的逆。AVX-512 版本可以对每个 k 用 `_mm512_movm_epi8` 把平面展开成每字节 0x00 / 0xFF，与 `1 << k` 相与后累加进结果，也可以用 `_mm512_mask_blend_epi8`。NEON 版本要先把平面的每 8 位复制到 8 个 lane，再用 `vtstq_u8` 与权重 `{1, 2, 4, ..., 128}` 展开。测试 `Ch17Exercise.TransposeInverse` 检查随机往返与 512 种单 bit 平面。

#### 练习 `planes_shift_and`（实践）

实现 `pair_match_chunk`：在位平面上找两字符模式 `first second`，结果标在 `second` 所在的位置。对每块，A = `eq_const(first)`，B = `eq_const(second)`，匹配是 `((A << 1) | carry) & B`，这是第 16 章 Shift-And 在模式长度为 2 时的特例。输入按 chunk 分段喂入，carry 要跨块也要跨 chunk 传递。

契约见 `kernels.hpp`：参数 `carry` 表示上一个 chunk 的最后一个字节等于 first，第一个 chunk 传 false。返回值是本 chunk 结束时的 carry，空 chunk 原样返回。`out` 中超出 `in.size()` 的位必须为 0。每块可以用 `load_planes` 取平面、用 `valid_mask` 去掉填充位置。测试 `Ch17Exercise.PairMatchChunks` 把随机输入切成长度 0..150 的 chunk，模式包含 0x00，长度不是 64 倍数的 chunk 会让 17.6 节描述的两种错误都暴露出来。完成后说明 A 与 B 中哪一个必须与 valid mask 相与才能保证输出正确，以及 carry 为什么要取 bit n - 1。

#### 练习 `bitslicing_limits`（思考）

(i) 说明 bitslicing 为什么没有凭空制造额外的信息并行性。用 17.7 节的指令计数说明，字节表示与位平面表示各自在一条指令中处理了多少输入位，收益从哪里来，又必须扣除什么。(ii) 说明尾部不足一个块时，为什么 NOT 特别容易造成虚假匹配。写出 256 个常量 c 各自让 `eq_const_planes(planes, c)` 在填充位置输出什么。`is_digit_planes` 在填充位置为 0，说明这并不意味着它可以省掉 valid mask。

#### 练习 `predicate_breakeven`（延伸）

扩充 `bench.cpp`，在同一块输入上分别测量：(i) 字节表示上的 K 个谓词，例如用 `_mm512_cmpeq_epi8_mask` 实现 K 个不同常量的 `eq_const`。(ii) 先转换一次、再在位平面上算 K 个 `eq_const_planes`。K 取 1、2、4、8、16。由测量得到 A、B、C，判断 A > B 是否成立，成立时算出 K > C / (A - B)。再把谓词换成 `ascii_classes_planes` 这类共享中间项的网络重复一次，报告结论时注明 CPU、编译器和重复次数。

## 本章 intrinsic

| 操作 | AVX-512 / x86 | NEON |
|---|---|---|
| 按位测试，得到位图 | `_mm512_test_epi8_mask`（`vptestmb`） | `vtstq_u8` + 第 2 章 `movemask64` |
| mask 到通用寄存器 | `_cvtmask64_u64` | `vgetq_lane_u64` |
| 每个 64 位 lane 内 8 × 8 比特转置 | `_mm512_gf2p8affine_epi64_epi8`（`vgf2p8affineqb`，GFNI） | 无单条对应 |
| 128 位子块内字节重排 | `_mm512_shuffle_epi8`（`vpshufb`） | `vqtbl1q_u8` |
| 跨整个寄存器的字节重排 | `_mm512_permutexvar_epi8`（`vpermb`，VBMI） | `vqtbl4q_u8`（4 个表寄存器） |
| 按控制字节从 64 位 lane 选位 | `_mm512_bitshuffle_epi64_mask`（BITALG，本章未用） | 无 |
| 位图展开为字节 mask（练习） | `_mm512_movm_epi8` / `_mm512_mask_blend_epi8` | `vtstq_u8` 配权重向量 |

`vqtbl1q_u8` 与 `vqtbl4q_u8` 只用来标出 NEON 上的对应指令，本章的 NEON 代码没有用到它们。

## 延伸阅读

- Henry S. Warren, Jr., *Hacker's Delight*（第 2 版）第 7 章：比特矩阵转置与 delta-swap 的推导，包括 8 × 8 转置的三步做法和更大矩阵的推广。
- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html)：查 `_mm512_gf2p8affine_epi64_epi8` 的伪代码，确认 `byte[7 - i]` 的下标方向，以及 `_mm512_bitshuffle_epi64_mask` 的控制字节格式。
- [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：查 `vtstq_u8` 与 `vpaddq_u8` 的定义。
- Robert D. Cameron, Ken Herdy, Ehsan Amiri, [Parallel Bit Stream Technology as a Foundation for XML Parsing Performance](https://www.balisage.net/Proceedings/vol4/html/Cameron01/BalisageVol4-Cameron01.html)（Balisage 2009）：Parabix 的代表性论文。读它如何从字节到位平面的转换出发，把字符分类和 XML 结构识别写成位流运算，再用 17.7 节的成本模型判断自己的任务是否适合这种表示。
- Robert D. Cameron 等，[Bitwise Data Parallelism in Regular Expression Matching](https://www2.cs.sfu.ca/~ashriram/papers/2014_PACT_GREP.pdf)（PACT 2014）：把位流方法推广到正则表达式匹配，读其中的 MatchStar，它用整数加法让匹配沿连续的字符类别位置传播，并按寄存器宽度分块传递进位。
