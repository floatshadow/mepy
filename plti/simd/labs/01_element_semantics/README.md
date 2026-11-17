# 第 1 章 · 元素语义、整数范围与转换

一条 SIMD 整数指令对每个 lane 做同一件事，但"同一件事"必须精确到位宽、符号和溢出行为。本章把三个小任务写成逐元素的数学定义，再分别映射到 AVX-512 与 NEON：ASCII 大写转小写、字节求和、16 位到 8 位的收窄。三个任务都很短，但它们分别引出了后面各章反复使用的三条约束：范围判断依赖回绕，求和依赖拓宽，收窄要选截断还是饱和。

先修：第 0 章（构建、测试与基线）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、各实现的声明和 `*_impls()` 列表 |
| `scalar.cpp` | 标量参考实现 |
| `x86.cpp` | AVX-512BW 实现 |
| `neon.cpp` | NEON 实现 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 各实现与标量参考的差分测试 |

```sh
cmake --build --preset release && ./build/release/labs/01_element_semantics/ch01_test
```

## 1.1 位没有类型，操作有类型

一个 128 位寄存器可以看作 16 个 8 位 lane、8 个 16 位 lane 或 4 个 32 位 lane。寄存器本身不记录这种划分，划分由每条指令决定。同一组位因此可以被不同指令按不同类型解释。

有三种转换经常被混为一谈。reinterpret 保留全部位，只改变后续指令的解释方式，例如把 16 个字节当作 8 个 16 位整数。拓宽（widen）把较窄元素的数值放进较宽元素，无符号数补零，有符号数复制符号位。收窄（narrow）把较宽元素放回较窄元素，此时要么截断高位，要么饱和（saturate）到目标类型的最值。

字节 `0xFF` 是一个具体例子。按 `uint8_t` 解释它是 255，按 `int8_t` 解释它是 -1。于是 `0xFF > 0x01` 在无符号比较下成立，在有符号比较下不成立。输入位没有任何变化，变化的只是比较指令选用的解释。

下面用具体的位说明 reinterpret 与拓宽，收窄的例子在 1.5 节。

- reinterpret：内存中的 4 个字节 `01 02 03 04` 当作两个 `uint16_t` 读出，得到 `0x0201 = 513` 与 `0x0403 = 1027`。x86-64 与 AArch64 都按小端序（little-endian）存放，低地址的字节是低 8 位。位没有变化，只是分组方式变了。
- 拓宽：字节 `0xFF` 按 `uint8_t` 补零拓宽为 `0x00FF = 255`，按 `int8_t` 复制符号位拓宽为 `0xFFFF`，即 16 位的 -1。两种拓宽各自保持原解释下的数值（255 与 -1），所以结果的位不同。

测试 `Ch01.ReinterpretAndWiden` 检查这两个例子。

整数加法也有两种语义。回绕（wrap-around）加法按模 2^w 计算，`uint8_t` 上 `250 + 10 = 4`。饱和加法把结果钳在类型范围内，`250 + 10 = 255`。SIMD 指令集为两者提供不同的指令。

C++ 标量代码则另有规则：`uint8_t` 与 `uint16_t` 运算前会被提升为 `int`。例如 `uint8_t a = 250, b = 10` 时 `a + b` 的类型是 `int`，值为 260，存回 `uint8_t` 才得到 4。提升后的运算若溢出 `int`，就是有符号整数溢出，属于未定义行为，例如两个值为 65535 的 `uint16_t` 相乘，乘积 4294836225 超过 `int` 的上界 2147483647。标量参考实现因此要显式写出类型转换，否则参考实现本身就可能出错。1.2 节给出一个具体的例子。

## 1.2 范围判断：一次减法加一次无符号比较

判断字节 `x` 是否是 `'A'..'Z'`，最直接的写法是两次比较再取与。本节把它改写为一次减法加一次比较，因为 SIMD 中每少一条比较就少一个 mask 要合并。

```cpp file=scalar.cpp
// 'A'..'Z' 平移后落在 0..25；小于 'A' 的字节在 uint8_t 上回绕到高值，同样不满足 <= 25。
bool is_upper(std::uint8_t x) { return static_cast<std::uint8_t>(x - 'A') <= 25; }
```

这行代码把区间 `[0x41, 0x5A]` 平移到 `[0, 25]`。大于 `'Z'` 的字节平移后大于 25。小于 `'A'` 的字节平移后为负数，按模 256 回绕到 `[0xBF, 0xFF]`，同样大于 25。下表逐个算出几个字节：

| `x` | `x - 'A'`（`int`） | 转为 `uint8_t` | `<= 25` |
|---|---|---|---|
| `'Q'` = `0x51` | 16 | 16 | 是 |
| `'Z'` = `0x5A` | 25 | 25 | 是 |
| `'a'` = `0x61` | 32 | 32 | 否 |
| `'@'` = `0x40` | -1 | 255（`0xFF`） | 否 |
| `0xFF` | 190 | 190（`0xBE`） | 否 |

表中 `'@'` 一行是这个技巧的要点：`'A'` 的前一个字节平移后得到最大的字节值 255，不会落进 `[0, 25]`。

`static_cast<std::uint8_t>` 不能省略。`x - 'A'` 的类型是 `int`，`'@' - 'A'` 等于 -1，而 -1 <= 25 成立。强制转换把结果拉回模 256 的世界，这正是 SIMD 字节减法的语义。

这个技巧有两个前提：(i) 区间不跨越回绕点，(ii) 比较必须是无符号的。如果误用有符号比较，`0xFF - 0x41 = 0xBE` 被解释为 -66，-66 <= 25 成立，`0xFF` 会被误判为大写字母。SIMD 化的任务是保持这个数学定义，C++ 的表面写法只是它的一种载体。

## 1.3 把范围判断搬到向量上

AVX-512 与 NEON 都提供字节减法和无符号字节比较，差别在比较结果的表示。AVX-512 把每个 lane 的比较结果压成 mask 寄存器 `k` 中的一位，NEON 把它写成一个与输入同宽的向量，每个 lane 全 1 或全 0。下面两段代码实现同一契约，读法上的差别都来自这一点。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) void lower_ascii_avx512(Bytes in, MutableBytes out) {
  const std::size_t n = in.size();
  const __m512i first = _mm512_set1_epi8('A');
  const __m512i span = _mm512_set1_epi8(25);
  const __m512i bit = _mm512_set1_epi8(0x20);
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(in.data() + i);
    // 无符号比较：(x - 'A') <= 25 的 lane 在 mask 中置 1。
    const __mmask64 upper = _mm512_cmple_epu8_mask(_mm512_sub_epi8(x, first), span);
    // merge-masking：upper 为 1 的 lane 取 x + 0x20，其余 lane 保留 x。
    const __m512i y = _mm512_mask_add_epi8(x, upper, x, bit);
    _mm512_storeu_si512(out.data() + i, y);
  }
  lower_ascii_scalar(in.subspan(i), out.subspan(i));
}
```

`__attribute__((target("avx512f,avx512bw")))` 只允许这一个函数使用 AVX-512F 与 BW 指令，文件其余部分仍按基线编译。调用者必须先确认 CPU 支持这些扩展，`kernels.hpp` 中的 `lower_ascii_impls()` 通过 `cpu::avx512bw()` 完成这一检查。

循环每次处理 64 个字节。`_mm512_sub_epi8` 是逐字节回绕减法，`_mm512_cmple_epu8_mask` 中的 `epu8` 表示无符号 8 位比较，结果是 64 位的 `__mmask64`，bit i 对应第 i 个字节。`_mm512_mask_add_epi8(src, k, a, b)` 在 `k` 的 bit i 为 1 时输出 `a[i] + b[i]`，为 0 时输出 `src[i]`。这种保留旧值的形式叫 merge-masking。另一种形式 zero-masking（intrinsic 名中带 `maskz`）把未选中的 lane 置零。本例需要保留非字母字节，所以选 merge-masking。

这里用加法而不用按位或，是因为 AVX-512 没有逐字节 merge-masking 的按位或：`_mm512_mask_or_epi32` 的 mask 粒度是 32 位。对 `'A'..'Z'`（`0x41..0x5A`），第 5 位（从 0 计数，即值为 `0x20` 的位）恒为 0，加 `0x20` 不产生进位，与或 `0x20` 结果相同。

```cpp file=neon.cpp
void lower_ascii_neon(Bytes in, MutableBytes out) {
  const std::size_t n = in.size();
  const uint8x16_t first = vdupq_n_u8('A');
  const uint8x16_t span = vdupq_n_u8(25);
  const uint8x16_t bit = vdupq_n_u8(0x20);
  std::size_t i = 0;
  for (; n - i >= 16; i += 16) {
    const uint8x16_t x = vld1q_u8(in.data() + i);
    // 比较结果是逐元素的 0xFF / 0x00，可直接当作位选择的 mask。
    const uint8x16_t upper = vcleq_u8(vsubq_u8(x, first), span);
    vst1q_u8(out.data() + i, vorrq_u8(x, vandq_u8(upper, bit)));
  }
  lower_ascii_scalar(in.subspan(i), out.subspan(i));
}
```

NEON 的 intrinsic 名字自带类型：`vsubq_u8` 中 `q` 表示 128 位寄存器，`u8` 表示无符号字节。`vcleq_u8` 的结果 `upper` 在大写字母处为 `0xFF`，其余为 `0x00`。`vandq_u8(upper, bit)` 因此在大写字母处得到 `0x20`，其余得到 0，再与 `x` 按位或。整个过程没有离开向量寄存器。

下面用 4 个字节 `A b @ Z` 走一遍两个实现。表中只列前 4 个 lane，数值都是十六进制：

| lane | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| `x` | `41`（`'A'`） | `62`（`'b'`） | `40`（`'@'`） | `5A`（`'Z'`） |
| `x - 'A'`（字节回绕减法） | `00` | `21` | `FF` | `19` |
| 是否 `<= 25`（`0x19`） | 是 | 否 | 否 | 是 |
| AVX-512：`upper` 的 bit | 1 | 0 | 0 | 1 |
| AVX-512：`x + 0x20` | `61` | `82` | `60` | `7A` |
| AVX-512：`y`（merge-masking） | `61`（`'a'`） | `62`（`'b'`） | `40`（`'@'`） | `7A`（`'z'`） |
| NEON：`upper` | `FF` | `00` | `00` | `FF` |
| NEON：`upper & 0x20` | `20` | `00` | `00` | `20` |
| NEON：`x \| (upper & 0x20)` | `61`（`'a'`） | `62`（`'b'`） | `40`（`'@'`） | `7A`（`'z'`） |

AVX-512 对每个 lane 都算出 `x + 0x20`，lane 1 和 2 上的 `82`、`60` 是无用的结果，merge-masking 按 mask 丢弃它们，保留原来的 `x`。NEON 不做选择，它让未选中的 lane 与 0 按位或，值自然不变。两条路径得到同一个输出 `a b @ z`。测试 `Ch01.LowerAsciiWorkedExample` 把这 4 个字节重复 16 次，得到 64 字节输入，让 AVX-512 与 NEON 都走主循环。

两个实现的差别可以总结为一张表：

| | AVX-512BW | NEON |
|---|---|---|
| 每次处理 | 64 字节 | 16 字节 |
| 比较结果 | `__mmask64`，每 lane 一位 | `uint8x16_t`，每 lane 8 位全 1 或全 0 |
| 条件更新 | merge-masking 指令直接读 mask | 用 AND/OR 组合 |

表中最后一行在后续各章反复出现：x86 代码倾向于把条件留在 mask 寄存器中，NEON 代码倾向于把条件留在向量中。第 2 章讨论这两种表示在"提取位置"时的不同代价。

两个实现都用标量循环处理最后不足一块的字节。这个尾部策略最容易证明正确，第 22 章再比较 masked load 和临时缓冲两种替代方案。

## 1.4 求和：拓宽与累加的轮数

字节求和的结果会超出 8 位。16 个字节最大值的和是 16 × 255 = 4080，8 位累加器在第二个字节就可能溢出，16 位累加器能装下一块。问题在于连续累加多少块后 16 位也会溢出，以及何时把部分和转到更宽的类型。本节给出两种 ISA 的答案。

标量参考直接用 64 位累加：

```cpp file=scalar.cpp
std::uint64_t sum_bytes_scalar(Bytes in) {
  std::uint64_t sum = 0;
  for (const std::uint8_t x : in) {
    sum += x;
  }
  return sum;
}
```

x86 有一条专门的指令完成"8 个字节拓宽并求和"。`_mm512_sad_epu8(a, b)` 对每组 8 个字节计算 `|a[i] - b[i]|` 之和（sum of absolute differences，SAD），结果写进对应的 64 位 lane。令 `b` 为全零，它就成了"每 8 个字节求和"。例如 64 个输入字节依次为 0, 1, ..., 63 时：

| 64 位 lane | 0 | 1 | 2 | ... | 7 |
|---|---|---|---|---|---|
| 对应的字节 | 0..7 | 8..15 | 16..23 | ... | 56..63 |
| `_mm512_sad_epu8(x, 0)` | 28 | 92 | 156 | ... | 476 |

lane k 的值是 64k + 28，8 个 lane 之和为 2016 = 0 + 1 + ... + 63。每个和至多 8 × 255 = 2040，只占 64 位 lane 的低 16 位，其余位为 0。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw"))) std::uint64_t sum_bytes_avx512(Bytes in) {
  const std::size_t n = in.size();
  const __m512i zero = _mm512_setzero_si512();
  __m512i acc = zero; // 8 个 uint64 lane
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(in.data() + i);
    // SAD 对每组 8 个字节求 |x - 0| 之和，结果放在对应的 64-bit lane，上界 8*255。
    acc = _mm512_add_epi64(acc, _mm512_sad_epu8(x, zero));
  }
  return static_cast<std::uint64_t>(_mm512_reduce_add_epi64(acc)) +
         sum_bytes_scalar(in.subspan(i));
}
```

每块之后，8 个 64 位 lane 各增加至多 8 × 255 = 2040，任何可寻址的输入长度都不会使 64 位 lane 溢出。循环结束后 `_mm512_reduce_add_epi64` 把 8 个 lane 归约（reduce）成一个数。这个 intrinsic 在机器码中展开为若干条重排与加法，第 9 章会说明为什么 intrinsic 名字不保证一条指令。

NEON 没有 SAD，但有一组成对拓宽（pairwise widening）指令。`vpadalq_u8(acc, x)` 把 `x` 中相邻两个字节相加，结果拓宽为 16 位，再加到 `acc` 的 8 个 16 位 lane 上。例如 `x` 的 16 个字节为 0, 1, ..., 15 时，相邻两字节之和依次为 1, 5, 9, ..., 29，这 8 个数分别加到 `acc` 的 8 个 lane 上。

每块使每个 16 位 lane 至多增加 2 × 255 = 510。连续累加 k 块后的上界是 510k，使 510k 不超过 `uint16_t` 最大值 65535 的最大 k 是 128：128 × 510 = 65280 ≤ 65535，而 129 × 510 = 65790 > 65535。所以连续 128 块后必须把 16 位部分和倒进更宽的累加器，后文把这一步简称为倒出。

```cpp file=neon.cpp
std::uint64_t sum_bytes_neon(Bytes in) {
  const std::size_t n = in.size();
  uint64x2_t total = vdupq_n_u64(0);
  std::size_t i = 0;
  while (n - i >= 16) {
    // 每块让每个 uint16 lane 增加两个字节之和，至多 510。
    // 65535 / 510 ≈ 128.5，所以连续累加 128 块后必须把 uint16 lane 倒进更宽的累加器。
    uint16x8_t acc = vdupq_n_u16(0);
    for (int block = 0; block < 128 && n - i >= 16; ++block, i += 16) {
      acc = vpadalq_u8(acc, vld1q_u8(in.data() + i));
    }
    total = vpadalq_u32(total, vpaddlq_u16(acc));
  }
  return vaddvq_u64(total) + sum_bytes_scalar(in.subspan(i));
}
```

外层 `while` 每轮把 `acc` 清零，内层 `for` 的条件 `block < 128` 保证一轮至多累加 128 块，`n - i >= 16` 保证每块都完整。倒出时 `vpaddlq_u16` 把 8 个 16 位 lane 成对相加为 4 个 32 位 lane，`vpadalq_u32` 再成对相加并累加进 `total` 的 2 个 64 位 lane。最后 `vaddvq_u64` 横向相加两个 lane。各步的 lane 宽度如下：

```text
16 × u8    输入的一块
   |  每块：vpadalq_u8 把相邻两字节相加，累加进 acc（每 lane 每块至多 +510）
8 × u16    acc
   |  每轮（至多 128 块）倒出一次：vpaddlq_u16 成对相加
4 × u32
   |  vpadalq_u32 成对相加，累加进 total
2 × u64    total
   |  函数末尾：vaddvq_u64 横向相加
1 个 u64
```

测试 `Ch01.SumBytes` 用 70000 个 `0xFF` 检查这条路径：70000 字节是 4375 块，超过一轮的 128 块（2048 字节），若省掉倒出，16 位 lane 会回绕。

有一个更短的写法：每块调用 `vaddlvq_u8(x)` 直接得到 16 个字节的和，再加到标量上。我们不采用它，因为它在每块都做一次横向归约，再把结果从向量寄存器搬到通用寄存器。clang 18 为它生成的循环每块执行 `uaddlv`、`fmov` 与一条标量加法，分块累加每块只执行一条 `uadalp`，横向操作推迟到每 128 块一次。横向归约与寄存器间搬运的代价见 9.3 节。

## 1.5 收窄：截断与饱和

把 16 位数放回 8 位有两种语义。截断保留低 8 位，300 = `0x012C` 截断为 `0x2C` = 44。无符号饱和把超出范围的值钳到 255，300 饱和为 255。若把输入当作 `int16_t`、目标是 `int8_t`，饱和范围变为 -128..127，300 饱和为 127。三种结果都"正确"，契约要说明选哪一种。

下表对 4 个 16 位输入比较三种收窄：

| 16 位输入 | 截断 | 无符号饱和（`uint16_t` → `uint8_t`） | 有符号饱和（`int16_t` → `int8_t`） |
|---|---|---|---|
| `0x00C8` | `0xC8` | `0xC8`（200） | `0x7F`（127） |
| `0x012C` | `0x2C` | `0xFF`（255） | `0x7F`（127） |
| `0x8000` | `0x00` | `0xFF`（255） | `0x80`（-128） |
| `0xFFFF` | `0xFF` | `0xFF`（255） | `0xFF`（-1） |

同一个输入在三列中可以得到三个不同的字节，例如 `0x8000`。`0x00C8` 一行说明，同样是 200，按无符号解释在 8 位范围内，按有符号 8 位解释却越界。

两种 ISA 都为截断和饱和提供独立指令。AVX-512BW 的 `_mm512_cvtepi16_epi8` 截断 32 个 16 位 lane，`_mm512_cvtusepi16_epi8` 做无符号饱和，二者都输出 256 位结果。NEON 的 `vmovn_u16` 截断 8 个 lane，`vqmovn_u16` 做无符号饱和，名字中的 `q` 在这里表示饱和（saturating），与 `vsubq_u8` 中表示 128 位的 `q` 位置不同。练习 `narrow_saturate` 要求用这些指令实现饱和收窄。

## 1.6 浮点：先声明哪种等价

整数文本算法通常要求逐位相同（bit-exact）。浮点算法改变运算顺序后结果会变，所以契约要先声明三选一：逐位相同、给定误差界，或在特定环境下等价。

FMA（fused multiply-add）计算 `a * b + c` 只舍入一次，先乘后加则舍入两次。取 `a = 1 + 2^-12`，`c = -(1 + 2^-11)`。精确乘积 `a * a = 1 + 2^-11 + 2^-24`。float 在 `[1, 2)` 中相邻值间距为 2^-23，末项 2^-24 恰好是半个间距，按"就近舍入，平局取偶"被丢弃。于是先乘后加得到 0，FMA 得到 2^-24。测试 `Ch01.FmaRoundsOnce` 检查这两个值。这个例子说明，编译器把 `a * b + c` 收缩为一条 FMA 指令，或者向量实现用 FMA 而标量参考不用，都会改变浮点结果。

SIMD 求和改变加法的结合顺序。16 个 lane 各自累加，最后再把 16 个部分和两两相加（这种两两合并的结构叫归约树），这与标量从左到右累加的顺序不同。浮点加法每一步都舍入，结合顺序不同，结果一般不逐位相同。例如 float 在 2^24 = 16777216 到 2^25 之间相邻值的间距为 2，`(16777216 + 1) + 1` 的每次加 1 都恰好落在两个相邻值正中，按平局取偶舍回 16777216，而 `16777216 + (1 + 1)` 得到 16777218。测试 `Ch01.FloatAdditionOrder` 检查这两个值。

NaN、正负零、subnormal、舍入模式和 `-ffast-math` 也会影响结果。本教程的浮点实验（第 8 章）使用整数值的 float，并让所有部分和的绝对值不超过 2^24，使不同顺序的和仍然精确，从而可以逐位比较。

## 测试

`test.cpp` 中每个测试遍历 `*_impls()`，把每个实现与标量参考对照，这种做法叫差分测试（differential testing）。本章测试覆盖三类输入：(i) 全部 256 个字节值，(ii) 长度 0、1、15、16、17、63、64、65 等块边界附近的值，以及 1000 和 4099，(iii) 原地调用（`in` 与 `out` 相同）。`SumBytes` 另用 70000 个 `0xFF` 检查累加器倒出。`ReinterpretAndWiden`、`LowerAsciiWorkedExample`、`SumBytes` 中的 0..63 输入与 `FloatAdditionOrder` 把正文中手算的例子写成断言。

```sh
./build/release/labs/01_element_semantics/ch01_test --gtest_filter='Ch01.*'
```

在只有 x86 的机器上，NEON 实现可以交叉编译并在 qemu 下运行（`make aarch64`）。qemu 只验证正确性，它的运行时间不反映任何真实 CPU 的性能。

## 练习

#### 练习 `narrow_saturate`（推荐）

在 `exercises.cpp` 中实现 `narrow_saturate_scalar` 与本机对应的原生版本（x86 上是 `narrow_saturate_avx512`，AArch64 上是 `narrow_saturate_neon`）。契约见 `kernels.hpp`：把 `in` 的每个 `uint16_t` 收窄为 `uint8_t` 写到 `out`，大于 255 的值变为 255，要求 `out.size() >= in.size()`。

AVX-512 每次用 `_mm512_loadu_si512` 读 32 个 16 位元素（64 字节），用 `_mm512_cvtusepi16_epi8` 得到 32 字节的 `__m256i`，再用 `_mm256_storeu_si256` 存储。NEON 每次用 `vld1q_u16` 读 8 个元素，用 `vqmovn_u16` 得到 8 字节的 `uint8x8_t`，再用 `vst1_u8` 存储。不足一块的尾部调用 `narrow_saturate_scalar`。完成后 `Ch01Exercise.NarrowSaturate` 会从 skipped 变为实际检查，它用 0、1、254、255、256、300、65535 这些边界值和一个 1000 元素的长输入检查结果。

#### 练习 `sum_signed_bytes`（实践）

实现 `sum_signed_bytes_scalar` 与 `sum_signed_bytes_native`，把每个字节当作 `int8_t`（-128..127）求和，返回 `std::int64_t`。`sum_signed_bytes_native` 在 x86 上调用一个带 `target("avx512f,avx512bw")` 属性的辅助函数，调用前用 `cpu::avx512bw()` 检查，不支持时回退到标量版本。在 AArch64 上直接用 NEON。测试 `Ch01Exercise.SumSignedBytes` 先检查 `{0x00, 0x7F, 0x80, 0xFF}` 的和为 0 + 127 - 128 - 1 = -2，再在各种长度上把原生版本与标量版本对照。

SAD 只做无符号求和，但有一个恒等式可用：对任意字节 `x`，`int8_t(x) + 128 == uint8_t(x ^ 0x80)`。先在 0x00、0x7F、0x80、0xFF 四个值上手算验证这个恒等式，再用它把有符号求和归结为 `sum_bytes` 加一次修正（提示：n 个字节的修正量是 -128n，异或可以在主循环中对每块做一次）。

#### 练习 `reinterpret`（思考）

写出一对字节 `a`、`b`，使 `a < b` 在无符号解释下成立、在有符号解释下不成立。说明为什么 reinterpret 没有改变任何输入位，比较结果却改变了。

#### 练习 `float_order`（延伸）

用随机 float（不限于整数值）分别按标量顺序和 16 个 lane 分组顺序求和，打印两者之差。分组顺序指 lane j 依次累加 `x[j]`、`x[j + 16]`、`x[j + 32]`……，最后把 16 个部分和相加。再换成 0..100 之间的整数值 float、长度不超过 100000 重复一次，解释为什么第二次的差为 0（提示：此时所有部分和都不超过 10^7 < 2^24）。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 广播常量 | `_mm512_set1_epi8` | `vdupq_n_u8` |
| 非对齐读写 | `_mm512_loadu_si512` / `_mm512_storeu_si512` | `vld1q_u8` / `vst1q_u8` |
| 字节回绕减法 | `_mm512_sub_epi8` | `vsubq_u8` |
| 无符号字节比较 | `_mm512_cmple_epu8_mask`（结果为 mask） | `vcleq_u8`（结果为向量） |
| 条件更新 | `_mm512_mask_add_epi8`（merge-masking） | `vandq_u8` + `vorrq_u8` |
| 字节拓宽求和 | `_mm512_sad_epu8` + `_mm512_add_epi64` | `vpadalq_u8`、`vpaddlq_u16`、`vpadalq_u32` |
| 横向归约 | `_mm512_reduce_add_epi64` | `vaddvq_u64` |
| 截断 / 饱和收窄 | `_mm512_cvtepi16_epi8` / `_mm512_cvtusepi16_epi8` | `vmovn_u16` / `vqmovn_u16` |

## 延伸阅读

- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html)：按 intrinsic 名查操作定义、所需扩展和对应指令。本章的条目可在 Arithmetic、Compare、Convert 类别中找到。
- [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：按 intrinsic 名查 NEON 的类型、语义与对应 A64 指令。
