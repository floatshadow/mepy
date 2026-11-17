# 第 3 章 · Shuffle、局部边界与转置

shuffle 指令把元素从一个 lane 搬到另一个 lane。第 1 章的指令大多逐 lane 独立工作，本章的指令让 lane 之间交换数据。本章把每个重排写成一张显式的索引表，再实现三个任务：64 字节整体反转、一组越界索引的学习测试，以及 4×4 的 32 位矩阵转置。

三个任务各说明一点。反转说明宽寄存器内部有 16 字节的边界，局部 shuffle 跨不过去。越界索引说明 `vpshufb`、`vpermb` 与 NEON `TBL` 对"非法索引"各有约定，不能互换。转置说明一组固定的交错操作可以改变数据布局，后续各章在 AoS 与 SoA 之间切换时都要用到它。

先修：第 1 章（元素语义）、第 2 章（mask）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、各实现的声明和 `*_impls()` 列表 |
| `scalar.cpp` | 标量参考实现，以及四条重排指令的标量模型 |
| `x86.cpp` | AVX-512BW、AVX-512VBMI 与 SSE2 实现 |
| `neon.cpp` | NEON 实现 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 差分测试与越界索引的学习测试 |

```sh
cmake --build --preset release && ./build/release/labs/03_shuffle/ch03_test
```

## 3.1 把重排写成索引映射

我们用索引表描述重排。下面的函数是本章所有重排的共同定义，各条指令都是它在某个宽度、某种索引约束下的特例。

```cpp file=scalar.cpp
void permute_scalar(Bytes x, Bytes index, MutableBytes y) {
  for (std::size_t i = 0; i < y.size(); ++i) {
    y[i] = x[index[i]];
  }
}
```

输出位置 `i` 从输入位置 `index[i]` 取值。索引表按输出位置排列，它回答"位置 i 的值从哪里来"。同一个输入元素可以被取多次，也可以一次都不被取，所以这个定义同时覆盖排列、广播和查表。

以 8 个元素为例，反转的索引表是 `[7,6,5,4,3,2,1,0]`，相邻交换的索引表是 `[1,0,3,2,5,4,7,6]`。取 `x = [10,11,...,17]`，反转得到 `[17,16,...,10]`，相邻交换得到 `[11,10,13,12,15,14,17,16]`。

这两张表按"从哪里来"读和按"到哪里去"读结果相同，所以看不出方向。循环左移一位可以区分两种读法。它的索引表是 `[1,2,3,4,5,6,7,0]`，`y[0] = x[1]`，结果是 `[11,12,...,17,10]`。若把同一张表误读为"输入位置 i 去往 `index[i]`"，得到的是 `[17,10,11,...,16]`，即循环右移。本书的索引表一律按输出位置读。

验证重排时，我们用 `x = [0,1,2,...]` 作输入。此时 `y[i] = index[i]`，输出就是索引表本身。假如反转写错，输出为 `[7,6,5,4,0,1,2,3]`，位置 4 的输出值 0 直接显示它取了源位置 0。若用随机的大整数作输入，就要在输入中反查每个输出值的来源。测试 `Ch03.PermuteIotaShowsIndexMap` 对上面三张表检查 `y == index`，并检查循环左移作用于 `[10,...,17]` 的结果。

索引有两种来源。立即数（immediate）索引写在指令编码里，必须是编译期常量，例如 3.2 节 `_mm512_shuffle_i64x2` 的第三个参数。向量索引放在寄存器中，可以在运行时由数据算出，例如第 5 章按 mask 查出的压缩索引。立即数版本不占寄存器，也不需要从内存 load 常量。布局固定时，我们使用立即数版本，不为统一接口把编译期常量改写成向量索引。

有些指令接受两个源寄存器，把它们拼成一张更长的表。两源指令中哪一位选择源寄存器、两个源的先后顺序，以及结果是否覆盖某个源，各条指令不同。用到它们时要逐条查手册中的伪代码。

## 3.2 宽寄存器中的 16 字节子块

`vpshufb`（intrinsic `_mm512_shuffle_epi8`）是 x86 上最常用的字节 shuffle，但它的索引只在 16 字节的子块内有效。下面的标量模型写出了它的完整语义，3.3 节还会用它检查越界索引。

```cpp file=scalar.cpp
Block64 pshufb_model(const Block64 &table, const Block64 &index) {
  Block64 out{};
  for (std::size_t i = 0; i < 64; ++i) {
    // 最高位置零；否则只看低 4 位，并且只在 i 所在的 16 字节子块内选。
    const std::size_t base = i & ~std::size_t{15};
    out[i] = (index[i] & 0x80) ? 0 : table[base + (index[i] & 15)];
  }
  return out;
}
```

`base` 是输出位置 `i` 所在子块的起点，取值 0、16、32 或 48。索引字节最高位为 1 时输出 0，否则只用低 4 位在本子块内选字节，第 4 到 6 位被忽略。例如输出位置 37 在子块 2 中，`base = 32`。索引 5 使它取 `table[37]`，索引 21 也使它取 `table[37]`，因为 21 的低 4 位仍是 5。同一个索引 5 放在输出位置 3（子块 0）上取的是 `table[5]`。决定子块的是输出位置，索引只决定子块内的偏移。

64 字节反转的目标是 `out[i] = in[63 - i]`。只在子块内反转得到的是局部反转。下表列出两者在四个子块中的源位置。

| | 子块 0 | 子块 1 | 子块 2 | 子块 3 |
|---|---|---|---|---|
| 源位置 | 0..15 | 16..31 | 32..47 | 48..63 |
| 局部反转 | 15..0 | 31..16 | 47..32 | 63..48 |
| 整体反转 | 63..48 | 47..32 | 31..16 | 15..0 |

从表中可以看出，局部反转后每个字节仍留在原来的子块里，整体反转还要把子块的顺序倒过来。

这也说明了为什么把同一张 16 字节反转表 `[15,14,...,0]` 复制四次不能完成 64 字节反转。复制后的索引表在每个子块内都正确，但 `vpshufb` 只能从本子块取值。输入位置 0 的正确目的地是 63，局部反转只把它送到 15。测试 `Ch03.LocalReverseIsNotWholeReverse` 用标量模型检查这一点。整体反转还需要交换子块 0 与 3、子块 1 与 2。

### AVX-512BW：子块内反转加子块交换

AVX-512BW 版本分两步，先用 `vpshufb` 做局部反转，再用一条 128 位粒度的 shuffle 交换子块。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) Block64 reverse64_avx512bw(const Block64 &in) {
  const __m512i x = _mm512_loadu_si512(in.data());
  // 同一张 16 字节反转表复制到四个子块：vpshufb 只能在子块内选字节。
  const __m512i rev16 = _mm512_broadcast_i32x4(
      _mm_setr_epi8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0));
  const __m512i local = _mm512_shuffle_epi8(x, rev16);
  // 立即数 0x1B = [3,2,1,0]：结果子块 k 取 local 的子块 3 - k。
  const __m512i whole = _mm512_shuffle_i64x2(local, local, _MM_SHUFFLE(0, 1, 2, 3));
  Block64 out;
  _mm512_storeu_si512(out.data(), whole);
  return out;
}
```

`_mm_setr_epi8` 按内存顺序列出 16 个字节，第一个参数是字节 0，所以这张表的字节 i 是 15 - i。`_mm512_broadcast_i32x4` 把它复制到四个子块，`_mm512_shuffle_epi8(x, rev16)`（数据在前，索引在后）由此得到局部反转。

`_mm512_shuffle_i64x2(a, b, imm)` 以 16 字节子块为单位重排。立即数的 8 位分成四个 2 位字段，bit 2k+1..2k 是字段 k，它给出结果子块 k 取哪个源子块。结果子块 0、1 从 `a` 中选，子块 2、3 从 `b` 中选。宏 `_MM_SHUFFLE(z, y, x, w)` 等于 `(z << 6) | (y << 4) | (x << 2) | w`，参数从字段 3 写到字段 0。这里 `a` 与 `b` 都是 `local`，`_MM_SHUFFLE(0, 1, 2, 3)` 的值如下。

| 立即数的位 | 7..6 | 5..4 | 3..2 | 1..0 |
|---|---|---|---|---|
| 字段 | 3 | 2 | 1 | 0 |
| 值 | `00` = 0 | `01` = 1 | `10` = 2 | `11` = 3 |
| 含义 | 结果子块 3 取子块 0 | 结果子块 2 取子块 1 | 结果子块 1 取子块 2 | 结果子块 0 取子块 3 |

拼起来是 `0b00011011 = 0x1B`。表中每一列都满足"结果子块 k 取源子块 3 - k"，这正是子块顺序的反转。

跟踪输入位置 20 可以验证两步的组合。位置 20 在子块 1 中，偏移为 4。局部反转把它放到同一子块的偏移 15 - 4 = 11，即位置 16 + 11 = 27。子块交换把子块 1 移到子块 3 - 1 = 2，偏移不变，它最终落在 32 + 11 = 43，恰好是 63 - 20。

子块交换也可以用 `_mm512_permutexvar_epi64` 完成，索引向量为 `[6,7,4,5,2,3,0,1]`（以 64 位为单位）。我们不采用它，因为这个布局在编译期已知，立即数版本省掉一个 64 字节的索引常量。在本机用 GCC 14.2 编译时，函数体除 load 与 store 外是三条指令：`vbroadcasti32x4`（从内存读 16 字节常量）、`vpshufb` 与 `vshufi64x2 $0x1b`。

### AVX-512VBMI：一条全宽 permute

AVX-512VBMI 提供 `vpermb`（intrinsic `_mm512_permutexvar_epi8`），它的索引在整个 64 字节内有效。

```cpp file=scalar.cpp
Block64 vpermb_model(const Block64 &table, const Block64 &index) {
  Block64 out{};
  for (std::size_t i = 0; i < 64; ++i) {
    out[i] = table[index[i] & 63]; // 只看低 6 位，没有置零规则
  }
  return out;
}
```

`vpermb` 只读索引字节的低 6 位，高 2 位被忽略，也没有置零规则。有了它，64 字节反转就是一次 permute，索引表为 `[63,62,...,0]`。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw,avx512vbmi"))) Block64
reverse64_avx512vbmi(const Block64 &in) {
  const __m512i x = _mm512_loadu_si512(in.data());
  const __m512i index = _mm512_loadu_si512(kReverse64Index.data());
  Block64 out;
  _mm512_storeu_si512(out.data(), _mm512_permutexvar_epi8(index, x)); // 注意参数顺序：索引在前
  return out;
}
```

`kReverse64Index` 是 `x86.cpp` 中用 `constexpr` 生成的 64 字节表，位置 `i` 存 `63 - i`。`_mm512_permutexvar_epi8` 的第一个参数是索引，第二个是数据，与 `_mm512_shuffle_epi8` 的顺序相反。在本机 GCC 14.2 的输出中，函数体是一条读索引常量的 `vmovdqa64` 和一条 `vpermb`，数据的 load 被合并进 `vpermb` 的内存操作数。

两个 x86 版本的取舍在常量上。BW 版本用两条重排指令，常量只有 16 字节加一个立即数。VBMI 版本用一条重排指令，常量是 64 字节。在循环中两者的常量都只 load 一次，练习 `reverse_bytes` 中要把它们提到循环外。`kernels.hpp` 中的 `reverse64_impls()` 分别用 `cpu::avx512bw()` 与 `cpu::avx512vbmi()` 检查两个版本所需的扩展。

### NEON：四个 16 字节向量

NEON 寄存器只有 16 字节，64 字节的算法块由四个向量组成。子块交换因此不需要指令，只要把四个结果按相反顺序存储。

```cpp file=neon.cpp
uint8x16_t reverse16(uint8x16_t v) {
  const uint8x16_t r = vrev64q_u8(v); // [7..0, 15..8]
  return vextq_u8(r, r, 8);           // [15..8, 7..0]
}
```

```cpp file=neon.cpp
Block64 reverse64_neon(const Block64 &in) {
  Block64 out;
  // 输入第 k 个 16 字节向量反转后，写到输出的第 3 - k 个位置。
  for (std::size_t k = 0; k < 4; ++k) {
    vst1q_u8(out.data() + 16 * (3 - k), reverse16(vld1q_u8(in.data() + 16 * k)));
  }
  return out;
}
```

NEON 的 `REV` 系列只在 16、32 或 64 位的容器内反转，没有一条指令直接反转 128 位。`vrev64q_u8` 把 `[0,1,...,15]` 变成 `[7,...,0,15,...,8]`，每个 64 位半边内部已经反转。`vextq_u8(r, r, 8)` 从 `r` 与 `r` 的拼接中从字节 8 起取 16 字节，效果是交换两个半边，得到 `[15,...,0]`。`reverse64_neon` 把输入第 k 个向量反转后写到输出第 3 - k 个位置。在 zig 0.13 自带的 clang 18 下，循环被完全展开为四条 `rev64`、四条 `ext` 和两条交换了寄存器顺序的 `stp`。

三个版本对照如下。

| | AVX-512BW | AVX-512VBMI | NEON |
|---|---|---|---|
| 子块内反转 | `vpshufb` | `vpermb`（一步完成） | `vrev64q_u8` + `vextq_u8` |
| 子块顺序 | `vshufi64x2`，立即数 `0x1B` | 同上 | 逆序存储，无指令 |
| 重排常量 | 16 字节表 + 立即数 | 64 字节表 | 无 |

表中最后一行是选择实现时要计入的成本。三个版本的指令数相近，差别在常量 load 与所需扩展。测试 `Ch03.Reverse64` 用 `[0,1,...,63]` 检查每个位置，用随机输入与标量参考对照，并检查反转两次恢复原数据。

## 3.3 越界索引：同一个字节，四种结果

本节的测试检查指令本身的语义。这类测试叫学习测试（learning test）：先把手册上的语义写成标量模型和一组手算的期望值，再让原生指令跑同样的输入。`vpshufb`、`vpermb` 与 `TBL`/`TBX` 对"索引超出表"各有约定。下面的 `tbl_model`、`tbx_model` 与 3.2 节的 `pshufb_model`、`vpermb_model` 一起把它们写成代码。

```cpp file=scalar.cpp
Block16 tbl_model(const Block16 &table, const Block16 &index) {
  Block16 out{};
  for (std::size_t i = 0; i < 16; ++i) {
    out[i] = index[i] < 16 ? table[index[i]] : 0; // 整个索引字节与表长比较
  }
  return out;
}

Block16 tbx_model(const Block16 &dest, const Block16 &table, const Block16 &index) {
  Block16 out{};
  for (std::size_t i = 0; i < 16; ++i) {
    out[i] = index[i] < 16 ? table[index[i]] : dest[i];
  }
  return out;
}
```

NEON 的 `TBL`（`vqtbl1q_u8`）用整个索引字节与表长 16 比较，越界时输出 0。`TBX`（`vqtbx1q_u8`）多一个目标操作数 `dest`，越界时保留 `dest` 的原值。两者都不截取低位，这一点与 `vpshufb` 和 `vpermb` 都不同。

测试 `Ch03.OutOfRangeIndexSemantics` 把同一个索引字节 `k` 广播到所有位置，表中位置 `j` 的值设为 `100 + j`，这样输出 0 与"选中位置 0"可以区分。下表用源位置 `x[j]` 记录结果，`d` 表示 `TBX` 保留的目标原值。`vpshufb` 列出两个输出位置，因为它的结果取决于输出所在的子块。

| `k` | `vpshufb` 位置 0 | `vpshufb` 位置 32 | `vpermb` | `TBL` | `TBX` |
|---|---|---|---|---|---|
| 15 | `x[15]` | `x[47]` | `x[15]` | `x[15]` | `x[15]` |
| 16 | `x[0]` | `x[32]` | `x[16]` | 0 | `d` |
| 31 | `x[15]` | `x[47]` | `x[31]` | 0 | `d` |
| 63 | `x[15]` | `x[47]` | `x[63]` | 0 | `d` |
| 128 | 0 | 0 | `x[0]` | 0 | `d` |

逐行读这张表，三种约定的差别都落在 `k >= 16` 的行上。`k = 16` 时，`vpshufb` 只看低 4 位 0，于是取本子块的第 0 个字节，`vpermb` 取全宽的 `x[16]`，`TBL` 判为越界。`k = 128 = 0x80` 时，`vpshufb` 因最高位置零，`vpermb` 取 `128 & 63 = 0` 号位置，`TBL` 仍判为越界。

因此同一个"置零哨兵"不能在三种指令间通用。`0x80` 在 `vpshufb` 与 `TBL` 下都输出 0，在 `vpermb` 下却选中 `x[0]`。用 `vpermb` 时要另用 mask 置零，例如 zero-masking 形式 `_mm512_maskz_permutexvar_epi8`。把 `vpshufb` 的索引表移植到 NEON 时，也要检查表中是否依赖了低 4 位截取。

`TBX` 的保留语义可以把几张小表串起来。设索引 `k` 在 0..31 之间，先用 `TBL` 查表 0，再用 `k - 16` 对表 1 做 `TBX`。`k < 16` 时，`k - 16` 按字节回绕为 240 以上，`TBX` 保留第一次的结果。`k >= 16` 时，第一次 `TBL` 输出 0，`TBX` 用 `k - 16` 查到表 1 中的值。

例如 `k = 5` 时 `TBL` 得到表 0 的第 5 项，`5 - 16` 回绕为 245，`TBX` 保留它。`k = 20` 时 `TBL` 得到 0，`TBX` 用 4 取表 1 的第 4 项，也就是两张表拼成的 32 字节表中的第 20 项。测试 `Ch03.TbxChainsTwoTables` 对 `k = 0..31` 检查这个组合。

测试 `Ch03.ShuffleModelsMatchNativeOnAllIndices` 另外检查原生指令与标量模型在全部 256 个索引字节上一致。在 x86 上它覆盖 `vpshufb` 与 `vpermb`，在 qemu 下的 AArch64 上覆盖 `TBL` 与 `TBX`。

## 3.4 转置：从 AoS 到 SoA

四条记录各有四个 32 位字段 `a, b, c, d`。按记录连续存放的布局叫 AoS（array of structures），内存中依次是 `a0 b0 c0 d0 a1 b1 c1 d1 ...`。按字段连续存放的布局叫 SoA（structure of arrays），依次是 `a0 a1 a2 a3 b0 b1 ...`。SIMD 代码通常需要 SoA，因为一个向量中的所有 lane 应当是同一字段，例如四条记录的 `a` 一起做加法。

把四条记录看作 4×4 矩阵的四行，AoS 到 SoA 的转换就是矩阵转置。本章的契约是行主序 `m[4 * r + c]` 的原地转置。

```cpp file=scalar.cpp
void transpose4x4_scalar(Matrix4 &m) {
  for (std::size_t r = 0; r < 4; ++r) {
    for (std::size_t c = r + 1; c < 4; ++c) {
      std::swap(m[4 * r + c], m[4 * c + r]);
    }
  }
}
```

标量版本交换主对角线两侧的 6 对元素。输入 `[0,1,...,15]` 转置后，第 0 行是 `[0,4,8,12]`，第 1 行是 `[1,5,9,13]`，输出位置 `4r + c` 存 `4c + r`。

向量版本不能逐对交换，它用分层的交错操作完成。元素 (r, c) 的行号 r 与列号 c 各有 2 位，记为 `r1 r0` 与 `c1 c0`。转置前寄存器编号是 r，lane 编号是 c。转置后两者互换。每一层交错操作交换一对索引位，两层完成 4×4 转置，这种分层结构叫蝶形网络（butterfly network）。8×8 转置需要三层，第 17 章的 bitslicing 把同样的分层交换用在位矩阵上。

### NEON：trn 与 64 位拼接

NEON 版本中每层恰好交换一对索引位，我们先读它。

```cpp file=neon.cpp
void transpose4x4_neon(Matrix4 &m) {
  const uint32x4_t r0 = vld1q_u32(m.data() + 0); // [a0 b0 c0 d0]
  const uint32x4_t r1 = vld1q_u32(m.data() + 4); // [a1 b1 c1 d1]
  const uint32x4_t r2 = vld1q_u32(m.data() + 8);
  const uint32x4_t r3 = vld1q_u32(m.data() + 12);
  // 第一层：32 位 trn 交换行号与列号的低位。
  const uint32x4x2_t t01 = vtrnq_u32(r0, r1); // [a0 a1 c0 c1], [b0 b1 d0 d1]
  const uint32x4x2_t t23 = vtrnq_u32(r2, r3); // [a2 a3 c2 c3], [b2 b3 d2 d3]
  // 第二层：按 64 位半边拼接，交换行号与列号的高位。
  vst1q_u32(m.data() + 0, vcombine_u32(vget_low_u32(t01.val[0]), vget_low_u32(t23.val[0])));
  vst1q_u32(m.data() + 4, vcombine_u32(vget_low_u32(t01.val[1]), vget_low_u32(t23.val[1])));
  vst1q_u32(m.data() + 8, vcombine_u32(vget_high_u32(t01.val[0]), vget_high_u32(t23.val[0])));
  vst1q_u32(m.data() + 12, vcombine_u32(vget_high_u32(t01.val[1]), vget_high_u32(t23.val[1])));
}
```

`vtrnq_u32(x, y)` 返回两个向量。`val[0]` 是 `[x0 y0 x2 y2]`，`val[1]` 是 `[x1 y1 x3 y3]`。以输入 `[0,...,15]` 为例，`r0 = [0,1,2,3]`，`r1 = [4,5,6,7]`，于是 `t01.val[0] = [0,4,2,6]`，`t01.val[1] = [1,5,3,7]`。在 `t01` 中，元素 (r, c) 落在 `val[c0]` 的 lane `2·c1 + r0`。行号低位 r0 进入了 lane 编号，列号低位 c0 进入了寄存器编号，第一层交换了这一对位。

第二层用 `vget_low_u32` / `vget_high_u32` 按列号高位 c1 取 64 位半边，再用 `vcombine_u32` 把来自 `t01`（r1 = 0）与 `t23`（r1 = 1）的半边拼起来。拼接后寄存器编号是 `2·c1 + c0 = c`，lane 编号是 `2·r1 + r0 = r`，转置完成。以输入 `[0,...,15]` 为例，`t01.val[0] = [0,4,2,6]`，`t23.val[0] = [8,12,10,14]`，两者低半边拼成第 0 行 `[0,4,8,12]`。

跟踪单个元素可以看到两层各移动了哪一位。值 6 是元素 (r, c) = (1, 2)，即 `r1 r0 = 01`，`c1 c0 = 10`。

| 阶段 | 寄存器 | lane | 寄存器编号由谁决定 | lane 编号由谁决定 |
|---|---|---|---|---|
| 输入 | `r1`（第 1 行） | 2 | r = 1 | c = 2 |
| 第一层后 | `t01.val[0]` | 3 | r1 = 0 选 `t01`，c0 = 0 选 `val[0]` | 2·c1 + r0 = 3 |
| 第二层后 | 第 2 行 | 1 | 2·c1 + c0 = 2 | 2·r1 + r0 = 1 |

第二层后值 6 存在 `m[4 · 2 + 1] = m[9]`，转置的定义要求位置 `4r + c = 9`（r = 2，c = 1）存 `4c + r = 6`，两者一致。

### SSE2：unpack

x86 上对应的工具是 `unpack` 系列。SSE2 是 x86-64 基线，`transpose4x4_impls()` 不做检测，但函数仍按约定标注 `target("sse2")` 并以 `_sse2` 命名。

```cpp file=x86.cpp
__attribute__((target("sse2"))) void transpose4x4_sse2(Matrix4 &m) {
  auto *p = reinterpret_cast<__m128i *>(m.data());
  const __m128i r0 = _mm_loadu_si128(p + 0); // [a0 b0 c0 d0]
  const __m128i r1 = _mm_loadu_si128(p + 1); // [a1 b1 c1 d1]
  const __m128i r2 = _mm_loadu_si128(p + 2);
  const __m128i r3 = _mm_loadu_si128(p + 3);
  // 第一层：32 位交错，把两行配成 (行, 列) 对。
  const __m128i t0 = _mm_unpacklo_epi32(r0, r1); // [a0 a1 b0 b1]
  const __m128i t1 = _mm_unpacklo_epi32(r2, r3); // [a2 a3 b2 b3]
  const __m128i t2 = _mm_unpackhi_epi32(r0, r1); // [c0 c1 d0 d1]
  const __m128i t3 = _mm_unpackhi_epi32(r2, r3); // [c2 c3 d2 d3]
  // 第二层：64 位交错，把两对拼成一整列。
  _mm_storeu_si128(p + 0, _mm_unpacklo_epi64(t0, t1)); // [a0 a1 a2 a3]
  _mm_storeu_si128(p + 1, _mm_unpackhi_epi64(t0, t1)); // [b0 b1 b2 b3]
  _mm_storeu_si128(p + 2, _mm_unpacklo_epi64(t2, t3)); // [c0 c1 c2 c3]
  _mm_storeu_si128(p + 3, _mm_unpackhi_epi64(t2, t3)); // [d0 d1 d2 d3]
}
```

`_mm_unpacklo_epi32(x, y)` 交错两个输入的低半边，得到 `[x0 y0 x1 y1]`，`_mm_unpackhi_epi32` 交错高半边。它是 zip（NEON 中对应 `vzip1q_u32` / `vzip2q_u32`），与本章 NEON 版本用的 trn 不同，所以中间结果的排列也不同。`t0 = [a0 a1 b0 b1]` 已经按字段配对，`trn` 的 `t01.val[0]` 则是 `[a0 a1 c0 c1]`。第二层的 `_mm_unpacklo_epi64` / `_mm_unpackhi_epi64` 以 64 位为单位交错，把 `t0` 与 `t1` 拼成字段 a、b 的整列。两层各 4 条，共 8 条重排指令。

intrinsic 接受两个输入并返回新值，看起来不修改输入，但它对应的 SSE 指令编码只有两个操作数，目的寄存器同时是一个源寄存器。所以编译器要先复制还会被用到的输入。在本机 GCC 14.2 的输出中，8 条 `punpck*` 之外另有 4 条 `movdqa` 寄存器复制。用 AVX 的三操作数编码可以省掉这些复制，那需要额外的 `target`，本章不做。

测试 `Ch03.Transpose4x4` 检查三件事：(i) 输入 `[0,...,15]` 转置后位置 `4r + c` 存 `4c + r`，(ii) 随机输入与标量参考一致，(iii) 转置两次恢复原数据。

## 测试

`test.cpp` 分两类。差分测试遍历 `reverse64_impls()` 与 `transpose4x4_impls()`，用 `[0,1,2,...]` 逐位置检查映射，用固定种子的随机输入与标量参考对照，并检查反转和转置作用两次后恢复原数据。

学习测试固定 `k = 15, 16, 31, 63, 128` 五个索引，检查四条指令的输出与 3.3 节的表一致，再在全部 256 个索引字节上对照原生指令与标量模型。这五个索引分别位于 16 字节表的末尾、刚越过 16 字节、32 字节末尾、64 字节末尾和最高位。其余分界点，例如 `vpermb` 在 64 处的回绕，由 256 个索引字节的对照覆盖。`Ch03.TbxChainsTwoTables` 检查 3.3 节用 `TBL` 加 `TBX` 查 32 字节表的组合。

```sh
./build/release/labs/03_shuffle/ch03_test --gtest_filter='Ch03.*'
```

`ch03_test` 在 x86 上运行 `vpshufb` 与 `vpermb` 的原生版本，`TBL` 与 `TBX` 只运行标量模型。AArch64 上正好相反。NEON 版本已在 qemu 下验证正确性（`make aarch64`）。

## 练习

#### 练习 `reverse_bytes`（推荐）

在 `exercises.cpp` 中实现 `reverse_bytes_scalar` 与本机对应的原生版本（x86 上是 `reverse_bytes_avx512`，AArch64 上是 `reverse_bytes_neon`）：原地反转任意长度的缓冲区，`buf[i]` 与 `buf[n - 1 - i]` 互换，不读写 `buf` 以外的字节。

用两个指针 `lo`、`hi` 从两端向中间推进。剩余长度不少于两块时，读首块与尾块，各自反转后交换位置写回。剩余长度在一块与两块之间时，首块与尾块重叠。只要两块都在写之前读出，重叠部分被两次写入相同的值。请先证明这一点，再写代码。剩余不足一块时用标量处理。AVX-512 版本的块是 64 字节，可复用 `reverse64_avx512bw` 的指令序列，反转表在循环外 load 一次。NEON 版本以 16 字节为块，使用 `vrev64q_u8` 与 `vextq_u8`。

`Ch03Exercise.ReverseBytes` 检查长度 0 到 200 的每一个值，`Ch03Exercise.ReverseBytesGuardPage` 把缓冲区放在保护页之前，检查读写都不越过末尾。

#### 练习 `transpose8x8_u16`（实践）

实现 `transpose8x8_u16_scalar` 与原生版本（`transpose8x8_u16_sse2` 或 `transpose8x8_u16_neon`），对 8×8 的 `uint16_t` 矩阵做原地转置。行号与列号各有 3 位，蝶形网络需要三层。x86 用 SSE2 的 `_mm_unpacklo/hi_epi16`、`_epi32`、`_epi64` 各一层，每层 8 条，共 24 条。NEON 用 `vtrnq_u16`、`vtrnq_u32`，最后一层用 `vtrn1q_u64` / `vtrn2q_u64` 或 `vcombine`。先用输入 `[0,...,63]` 写出每一层后各寄存器的内容，再写代码。`Ch03Exercise.Transpose8x8U16` 检查逐位置映射和转置两次恢复原数据。

#### 练习 `field_sum`（思考）

一组记录按 AoS 存放，每条记录有 a、b、c、d 四个 32 位字段。如果只需要对字段 a 求和，什么情况下值得先把整个数组转置成 SoA。请把转置的指令数、写回 SoA 所需的存储带宽，以及转置结果被后续计算复用的次数都计入比较，并与直接按步长 16 字节读取字段 a 的方案对照。

#### 练习 `vld4`（延伸）

NEON 的结构化 load `vld4q_u8` 一次读 64 字节，把字节 `4j + k` 放进第 k 个向量的 lane j，即一次完成 4 路交错拆分。用两轮 `vuzp1q_u8` / `vuzp2q_u8` 手写同样的拆分，用 `[0,...,63]` 验证两者结果一致。clang 18 编译 `transpose4x4_neon` 时，已经把 `r2`、`r3` 的 load 与第一层重排合成了一条 `ld4 { v2.2s, v3.2s, v4.2s, v5.2s }`。结构化 load 并不免费，它在不同核心上占用的执行资源不同。要比较两种写法，需要在 AArch64 硬件上测量，qemu 的运行时间不能作为依据。

## 本章 intrinsic

| 操作 | AVX-512 / SSE2 | NEON |
|---|---|---|
| 16 字节子块内字节 shuffle | `_mm512_shuffle_epi8`（`vpshufb`） | `vqtbl1q_u8`（`TBL`） |
| 越界保留原值的查表 | 无直接对应，用 merge-masking | `vqtbx1q_u8`（`TBX`） |
| 全宽字节 permute | `_mm512_permutexvar_epi8`（`vpermb`，VBMI） | 无单条对应 |
| 16 字节子块重排（立即数） | `_mm512_shuffle_i64x2` | 逆序存储 |
| 64 位元素 permute（向量索引） | `_mm512_permutexvar_epi64` | |
| 广播 16 字节 | `_mm512_broadcast_i32x4` | |
| 容器内反转 / 拼接截取 | | `vrev64q_u8` / `vextq_u8` |
| 32 位交错 | `_mm_unpacklo_epi32` / `_mm_unpackhi_epi32` | `vtrnq_u32`、`vzip1q_u32` / `vzip2q_u32` |
| 64 位交错 | `_mm_unpacklo_epi64` / `_mm_unpackhi_epi64` | `vcombine_u32` + `vget_low_u32` / `vget_high_u32` |
| 结构化 load | | `vld4q_u8` |

## 延伸阅读

- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html)：Swizzle 类别列出本章全部 x86 重排 intrinsic。先读每条的伪代码，再看所需扩展，最后才看延迟数据。
- [x86 指令参考：PSHUFB](https://www.felixcloutier.com/x86/pshufb) 与 [VPERMB](https://www.felixcloutier.com/x86/vpermb)：Intel SDM 第 2 卷条目的网页版，伪代码中可以直接读到 3.3 节的置零位与低位截取。
- [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：按 intrinsic 名查 `vqtbl1q_u8`、`vqtbx1q_u8`、`vtrnq_u32`、`vld4q_u8` 的语义与对应 A64 指令。
- [Arm A64 Instruction Set Architecture](https://developer.arm.com/documentation/ddi0602/latest)：`TBL`、`TBX`、`TRN1`/`TRN2`、`ZIP1`/`ZIP2`、`LD4` 的架构伪代码。
