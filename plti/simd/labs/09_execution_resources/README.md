# 第 9 章 · 执行资源与生成代码

第 8 章用延迟（latency）与吞吐量（throughput）估算一条依赖链的下界。本章讨论另一类下界：循环中没有长依赖链时，每块需要的执行资源决定了它最快能跑多快。同一段源码中，指令条数、μop 条数和执行端口的占用是三个不同的量。只数指令或只看源码行数，可能得出错误的预测。

我们以第 4 章的结构标点计数为实验对象，把查表与六次比较两种分类方式各写成 1、2、4 块展开的版本。先从生成的汇编数出每块的指令，按执行端口算出资源下界，再在本机上测量，最后找出预测与测量不一致的地方，并说明需要哪种证据才能解释它们。本章的目标是解释"指令更少却不更快"这类现象。

先修：第 4 章（字符分类），第 8 章（延迟与依赖链）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、12 个原生变体的声明、`*_impls()` 列表、练习声明 |
| `scalar.cpp` | 标量参考实现 |
| `x86.cpp` | AVX-512BW 实现：两种分类方式 × 三种展开量 |
| `neon.cpp` | NEON 实现：同样的六个变体 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 各变体与标量参考的差分测试 |
| `bench.cpp` | 两种分类方式 × 三种展开量 × 两种长度，加标量参考 |

```sh
cmake --build --preset release && ./build/release/labs/09_execution_resources/ch09_test
make bench CH=09
make asm    # 汇编写到 build/release/assembly/09_execution_resources_x86.cpp.s
```

## 9.1 从指令数到资源需求

本节给出资源下界的定义，并用一个教学例子说明它为什么与指令数不同。

一条机器指令在后端被拆成一个或多个 μop。每个 μop 只能在若干个执行端口中的某一个上执行，每个端口每周期最多开始一个 μop。于是对任何一组端口 S，循环每块需要的周期数至少是"只能在 S 中执行的 μop 数"除以 S 中的端口数。在所有 S 上取最大值，就得到资源下界：

> 资源下界 = max_S N(S) / |S|，其中 N(S) 是可用端口全部落在 S 之内的 μop 数，|S| 是 S 中的端口数。

本章用每块（64 字节）的周期数 cycles/block 作单位。

先看一个假想的例子，其中的数字是教学假设，不对应某个具体 CPU。方案 A 每块执行 4 条 shuffle，假设 shuffle 只能在一个端口上执行，这个端口每周期接受 1 条，方案 A 的下界就是 4 cycles/block。方案 B 每块执行 6 条逻辑运算，假设逻辑运算可以分布到三个端口上，总容量每周期 3 条，下界是 6 / 3 = 2 cycles/block。B 的指令比 A 多一半，下界却只有 A 的一半。

一条 μop 能用多个端口时，它只计一次，按最有利的分配分摊到这些端口上。看一个小例子：每块有 3 个只能用 p5 的 μop，以及 1 个 p0 与 p5 都能用的 μop。最有利的分配是把后者放到 p0，p5 忙 3 个周期，p0 忙 1 个周期，下界是 3。按上面的公式算得同样的结果：S = {p5} 给出 3 / 1 = 3，S = {p0, p5} 给出 4 / 2 = 2，最大值是 3。

这个例子中有两种常见的错误算法。(i) 把那个灵活的 μop 在每个可用端口上各计一次，p5 得 4，下界被高估成 4。(ii) 默认把它平均分给两个端口，p5 得 3.5，同样偏高。9.2 节的查表版会给出一个本机上的例子：正确的分摊得到 3.5 cycles/block，重复计数得到 5。

执行端口不是唯一的资源。前端每周期能取指、解码并分配的 μop 有上限。循环体过大时，它可能放不进解码后的 μop 缓存。分支要占用分支单元，还可能预测失败。后端的物理寄存器、重排序缓冲区和调度队列的容量有限，长延迟操作多时可能先耗尽这些容量。资源下界是所有这些下界中的一个，测量时要逐一排除其他几个。

## 9.2 两种分类器的资源账

本节写出实验代码，从汇编中数出每块的指令，再查每条指令的端口，算出两种分类方式的资源下界。

契约是统计 `in` 中 JSON 结构标点 `, : [ ] { }` 的个数。标量参考逐字节调用第 4 章的 `is_structural_scalar`：

```cpp file=scalar.cpp
std::size_t count_structural_scalar(Bytes in) {
  std::size_t count = 0;
  for (const std::uint8_t x : in) {
    count += ch04::is_structural_scalar(x);
  }
  return count;
}
```

例如 `{"a":[1,2]}` 的 11 个字节中有 6 个标点，测试 `Ch09.ScalarExample` 检查这个值。

### 分类器与计数循环

第 4 章的 `structural64_avx512` 位于另一个翻译单元，本工程关闭了 LTO，从本章调用它不会被内联，每块都要付一次调用和两次表 load 的代价。我们因此把两种分类方式在本章重写成两个小类：构造函数在循环外准备常量，`operator()` 是每块的工作。查表版与第 4 章 4.4 节的指令序列相同：

```cpp file=x86.cpp
// 第 4 章查表版的分类，拆成两部分：构造函数在循环外准备三个常量，operator() 是每块的工作。
struct Lookup {
  __m512i lo_table;
  __m512i hi_table;
  __m512i nibble;

  __attribute__((target("avx512f,avx512bw"))) Lookup()
      : lo_table(_mm512_broadcast_i32x4(
            _mm_loadu_si128(reinterpret_cast<const __m128i *>(ch04::structural_tables.lo.data())))),
        hi_table(_mm512_broadcast_i32x4(
            _mm_loadu_si128(reinterpret_cast<const __m128i *>(ch04::structural_tables.hi.data())))),
        nibble(_mm512_set1_epi8(0x0F)) {}

  __attribute__((target("avx512f,avx512bw"))) __mmask64 operator()(const std::uint8_t *p) const {
    const __m512i x = _mm512_loadu_si512(p);
    const __m512i lo = _mm512_and_si512(x, nibble);
    const __m512i hi = _mm512_and_si512(_mm512_srli_epi16(x, 4), nibble);
    return _mm512_test_epi8_mask(_mm512_shuffle_epi8(lo_table, lo),
                                 _mm512_shuffle_epi8(hi_table, hi));
  }
};
```

成员函数各自带 `target` 属性，因为属性不会从调用者传给被调用的函数。比较版 `Compare` 的写法相同，它保存六个广播常量，`operator()` 对六个常量各做一次 `_mm512_cmpeq_epi8_mask`，再把六个 `__mmask64` 或起来。

计数循环是一个模板，分类方式与展开量 U 都是模板参数：

```cpp file=x86.cpp
template <class Classify, unsigned U>
__attribute__((target("avx512f,avx512bw"))) std::size_t count_blocks(Bytes in) {
  const Classify classify;
  const std::uint8_t *p = in.data();
  const std::size_t n = in.size();
  std::size_t acc[U] = {};
  std::size_t i = 0;
  for (; n - i >= 64 * U; i += 64 * U) {
    // 要求编译器完全展开：不展开时 acc 只能按下标留在栈上（9.3 节）。
#pragma GCC unroll 16
    for (unsigned k = 0; k < U; ++k) {
      acc[k] += static_cast<std::size_t>(std::popcount(classify(p + i + 64 * k)));
    }
  }
  for (; n - i >= 64; i += 64) {
    acc[0] += static_cast<std::size_t>(std::popcount(classify(p + i)));
  }
  std::size_t count = 0;
  for (unsigned k = 0; k < U; ++k) {
    count += acc[k];
  }
  return count + count_structural_scalar(in.subspan(i));
}
```

主循环每轮处理 U 个 64 字节块，块 k 的 popcount 加到 `acc[k]`。U 个累加器互不依赖，第 8 章意义上的循环携带依赖每块只有一次 1 周期的加法。剩余不足 U 块的整块由第二个循环逐块处理，不足 64 字节的尾部交给标量。例如长度 200、U = 2 时，主循环执行 1 轮，覆盖 128 字节，逐块循环再处理 1 块，标量处理最后 8 字节。`count_lookup_avx512_u1` 等六个导出函数只是 `count_blocks<Lookup, 1>` 等实例的包装。

NEON 版 `neon.cpp` 用同一个模板，分类器按第 4 章 4.5 节的写法处理四个 16 字节向量，再用第 2 章的 `ch02::movemask64` 合成位图：

```cpp file=neon.cpp
  uint8x16_t classify16(uint8x16_t x) const {
    return vtstq_u8(vqtbl1q_u8(lo_table, vandq_u8(x, nibble)),
                    vqtbl1q_u8(hi_table, vshrq_n_u8(x, 4)));
  }
  std::uint64_t operator()(const std::uint8_t *p) const {
    return ch02::movemask64(classify16(vld1q_u8(p)), classify16(vld1q_u8(p + 16)),
                            classify16(vld1q_u8(p + 32)), classify16(vld1q_u8(p + 48)));
  }
```

### 从汇编数指令

下面是本机 GCC 14.2 `-O3` 为 `count_lookup_avx512_u1` 生成的主循环，取自 `objdump -d --no-show-raw-insn` 的输出：

```asm
  80:	vmovdqu64 (%rax),%zmm0
  86:	add    $0x40,%rax
  8a:	vpsrlw $0x4,%zmm0,%zmm1
  91:	vpandd %zmm2,%zmm0,%zmm0
  97:	vpandd %zmm2,%zmm1,%zmm1
  9d:	vpshufb %zmm0,%zmm3,%zmm0
  a3:	vpshufb %zmm1,%zmm4,%zmm1
  a9:	vptestmb %zmm1,%zmm0,%k0
  af:	kmovq  %k0,%rdx
  b4:	popcnt %rdx,%rdx
  b9:	add    %rdx,%rbx
  bc:	cmp    %rax,%rcx
  bf:	jne    80
```

这是 AT&T 语法，目的操作数写在最后，例如 `vpandd %zmm2,%zmm0,%zmm0` 把 `zmm0` 与 `zmm2` 的按位与写回 `zmm0`。循环体是 13 条指令，三个常量在 `zmm2`（`0x0F`）、`zmm3`（低 nibble 表）、`zmm4`（高 nibble 表）中，构造函数的 load 已被提到循环外。

对照 `Lookup::operator()` 逐条读：`vmovdqu64` 是 `_mm512_loadu_si512`，`vpsrlw` 是 `_mm512_srli_epi16(x, 4)`，两条 `vpandd` 分别取出低 nibble 与高 nibble，两条 `vpshufb` 是两次查表，`vptestmb` 是 `_mm512_test_epi8_mask`。

其余 6 条属于 `count_blocks`。`kmovq` 把 mask 搬到通用寄存器，`popcnt` 数出其中的 1，`add %rdx,%rbx` 是唯一的循环携带累加，三者合起来是 `acc[0] += std::popcount(...)`。`target("avx512f,avx512bw")` 也让 `std::popcount` 编译成一条 `popcnt`。`add $0x40,%rax`、`cmp` 与 `jne` 是循环控制。

比较版 `count_cmp_avx512_u1` 的主循环是 23 条指令。GCC 没有用 mask 寄存器上的 `korq` 合并结果，它把六个 mask 各用一条 `kmovq` 搬到通用寄存器，再用五条 `or` 合并：

```asm
 5d0:	vmovdqu64 (%rdx),%zmm0
 5d6:	add    $0x40,%rdx
 5da:	vpcmpeqb %zmm6,%zmm0,%k2
 5e1:	vpcmpeqb %zmm5,%zmm0,%k1
 5e8:	vpcmpeqb %zmm4,%zmm0,%k0
 5ef:	vpcmpeqb %zmm3,%zmm0,%k3
 5f6:	vpcmpeqb %zmm2,%zmm0,%k4
 5fd:	vpcmpeqb %zmm1,%zmm0,%k5
 604:	kmovq  %k1,%r14
 609:	kmovq  %k2,%rax
 60e:	or     %r14,%rax
 611:	kmovq  %k0,%r14
 616:	or     %r14,%rax
 619:	kmovq  %k3,%r11
 61e:	or     %r11,%rax
 621:	kmovq  %k4,%r10
 626:	kmovq  %k5,%rcx
 62b:	or     %r10,%rax
 62e:	or     %rcx,%rax
 631:	popcnt %rax,%rax
 636:	add    %rax,%rbx
 639:	cmp    %rdx,%rsi
 63c:	jne    5d0
```

把六个变体的主循环按类别计数，除以每轮的块数，得到下表。逻辑与移位指 `vpandd` 和 `vpsrlw`，整数运算指通用寄存器上的 `add`、`or`、`cmp`。

| 每块 | load | shuffle | 比较 / 测试 | 逻辑与移位 | mask 搬运 | popcount | 整数运算 | store | 分支 | 合计 |
|---|---|---|---|---|---|---|---|---|---|---|
| lookup u1 | 1 | 2 | 1 | 3 | 1 | 1 | 3 | 0 | 1 | 13 |
| lookup u2 | 1 | 2 | 1 | 3 | 1 | 1 | 2 | 0 | 0.5 | 11.5 |
| lookup u4 | 1 | 2 | 1 | 3 | 1 | 1 | 1.5 | 0 | 0.25 | 10.75 |
| cmp u1 | 1 | 0 | 6 | 0 | 6 | 1 | 8 | 0 | 1 | 23 |
| cmp u2 | 1 | 0 | 6 | 0 | 6 | 1 | 7 | 0 | 0.5 | 21.5 |
| cmp u4 | 1 | 0 | 6 | 0 | 6 | 1 | 6.5 | 0 | 0.25 | 20.75 |

从表中可以看出，展开只减少循环控制，每轮一次的指针加法、比较和分支被 U 块分摊。分类本身的指令数不随 U 变化。比较版每块比查表版多 10 条指令。它多出 5 次比较、5 条 mask 搬运与 5 条 `or`，少了 2 条 shuffle 与 3 条逻辑与移位。

### 查端口，算下界

每条指令的 μop 数和可用端口要查公开的测量数据。我们使用 uops.info，它在 Alder Lake-P 上测量过 AVX-512 指令。Alder Lake-P 的性能核与本机 Sapphire Rapids 都是 Golden Cove 核心，下表的端口数据取自 Alder Lake-P 一栏。服务器版本的核心在缓存等方面有差别，所以 9.5 节再用本机的计数器核对端口占用。

| 指令 | μop | 端口 |
|---|---|---|
| `vpshufb zmm, zmm, zmm` | 1 | p5 |
| `vpcmpeqb k, zmm, zmm` | 1 | p5 |
| `vptestmb k, zmm, zmm` | 1 | p5 |
| `vpandd zmm, zmm, zmm` | 1 | p0 或 p5 |
| `vpsrlw zmm, zmm, imm8` | 1 | p0 |
| `kmovq r64, k` | 1 | p0 |
| `korq k, k, k` | 1 | p0 |
| `popcnt r64, r64` | 1 | p1 |

从表中可以看出，512 位的 shuffle、比较和测试只能用 p5，mask 到通用寄存器的搬运只能用 p0。uops.info 中 ymm 形式的 `vpandd` 还可以用 p1，zmm 形式不行。读者在别的 CPU 上做同样的估算时，在 uops.info 的表格中按指令与操作数形式（例如 `VPSHUFB (ZMM, ZMM, ZMM)`）查找自己的微架构一栏。也可以查 Intel 优化手册中各核心的端口图，或者用 9.5 节的计数器直接测量。

查表版每块有 3 个只能用 p5 的 μop（两条 `vpshufb` 与 `vptestmb`），2 个只能用 p0 的 μop（`vpsrlw` 与 `kmovq`），以及 2 条可以用 p0 或 p5 的 `vpandd`。取 S = {p0, p5}，7 个 μop 分到两个端口，下界是 3.5 cycles/block。达到这个下界的分配是两条 `vpandd` 平均 1.5 条去 p0、0.5 条去 p5，两个端口各忙 3.5 个周期。只看 p5 得 3，只看 p0 得 2，都比 3.5 小。若把两条 `vpandd` 在 p0 和 p5 上各计一次，p5 得 5，p0 得 4，下界被高估成 5。

比较版每块有 6 条只能用 p5 的 `vpcmpeqb` 和 6 条只能用 p0 的 `kmovq`，p0 与 p5 都是 6，下界是 6 cycles/block。GCC 若改用 `korq` 合并，p0 上是 5 条 `korq` 加 1 条 `kmovq`，仍然是 6。

其余资源都不紧张。Golden Cove 的前端每周期分配 6 个 μop。查表版 u1 的 13 条指令中 `cmp` 与 `jne` 宏融合为一个 μop，共 12 个，前端下界是 2 cycles/block。比较版 u1 是 22 个 μop，下界约 3.67。比较版的 5 条 `or`、两条 `add`、融合后的分支与 `popcnt` 共 9 个整数 μop，p0、p5 之外还有三个整数端口可以执行它们，约需 3 cycles/block。每块的 load 只有一次。于是我们预测：查表版约 3.5 cycles/block，比较版约 6，两者都与展开量无关。

## 9.3 生成代码中的隐藏成本

9.2 节的估算以汇编为输入。源码与汇编之间有四类常见差别，它们都不能从源码行数看出来。本节在本章的代码与第 1 章的代码中各找一个实例。

### merge-masking 读取旧目标

merge-masking 指令在 mask 为 0 的 lane 上保留目标寄存器的旧值，所以旧目标是这条指令的一个输入。第 1 章的 `_mm512_mask_add_epi8(x, upper, x, bit)` 中，保留值 `x` 本来就是加法的输入，不增加依赖。若保留值是一个与本次运算无关的寄存器，例如上一轮的结果，这条指令就要等那个寄存器就绪，多出一条依赖链。语义允许把未选中的 lane 置零时，zero-masking（`maskz` 形式）不读旧目标，可以避免这条依赖。

merge-masking 还会约束寄存器分配，因为目标寄存器必须先装着旧值。例如把计数改写成 `acc = _mm512_mask_add_epi8(acc, k, acc, one)`，在我们试验的一个版本中，GCC 14.2 生成了两条额外的寄存器复制：

```asm
vptestmb  %zmm1,%zmm0,%k1
vmovdqa64 %zmm2,%zmm0
vpaddb    %zmm2,%zmm4,%zmm0{%k1}
vmovdqa64 %zmm0,%zmm2
```

两条 `vmovdqa64` 各占一个前端分配槽位。它们是否占用执行端口，取决于核心能否在重命名阶段消除寄存器复制。这一点要用计数器确认，静态的端口表给不出答案。

### 标量与向量寄存器之间的搬运

在 x86 上，`kmovq` 把 mask 搬到通用寄存器，比较版每块六条，全部在 p0 上，占满了 9.2 节算出的 6 个 p0 周期。在 NEON 上，`movemask64` 的结果在向量寄存器中，`std::popcount` 又需要向量指令 `cnt`。clang 18 把两者接在一起，位图不经过通用寄存器，每块只在最后用一条 `fmov` 把计数搬出。`count_lookup_neon_u1` 主循环的结尾是：

```asm
	addp	v4.16b, v4.16b, v4.16b
	cnt	v4.8b, v4.8b
	uaddlv	h4, v4.8b
	fmov	w13, s4
	add	x19, x13, x19
```

逐条读：`addp` 是 `movemask64` 的最后一次相邻字节相加，它把 64 位位图收拢到 `v4` 的低 8 个字节。`cnt v4.8b` 对这 8 个字节逐字节数 1，每个字节得到 0 到 8。`uaddlv h4, v4.8b` 把 8 个字节计数拓宽后相加，得到一个 16 位的和，即这一块的 popcount。`fmov` 把它搬到通用寄存器 `w13`，`add` 加到累加器 `x19`。

`count_lookup_neon_u2` 中连这条 `fmov` 也没有了。clang 把 `acc[0]` 与 `acc[1]` 合成一个 `uint64x2_t`，两块的位图用一条 `mov v5.d[1], v6.d[0]` 拼进一个寄存器后做一次 `cnt v5.16b`。

之后用 `uaddlp` 与 `uadalp` 逐级拓宽累加：`uaddlp` 把相邻两个 lane 相加并把元素宽度加倍，`uadalp` 做同样的成对相加，再把结果加到目标寄存器的旧值上。两条 `uaddlp` 把 16 个字节计数依次变成 8 个 16 位数、4 个 32 位数，最后一条 `uadalp v0.2d, v5.4s` 把它们变成 2 个 64 位数并加到 `v0` 上。`v0` 的两个 64 位 lane 就是 `acc[0]` 与 `acc[1]`。源码中两个标量累加器在生成代码中变成了一个向量累加器，计数全程留在向量寄存器中。

### 过度展开与 spill

展开让每轮同时存活的值成倍增加。寄存器不够时，编译器把一部分值 spill 到栈上，之后再 load 回来，原本在寄存器中完成的算法多出了访存。NEON 有 32 个 128 位向量寄存器。`count_cmp_neon_u4` 每轮有 16 个输入向量、6 个比较常量和大量中间结果。clang 18 在这个循环中每轮生成 5 条 spill 存储指令和 5 条重新 load 指令，另有 15 条 `movi` 在循环内重新生成本应常驻寄存器的比较常量。同一份源码在 x86 上的 u4 版本没有 spill，AVX-512 也有 32 个向量寄存器，但每块只需要 1 个输入寄存器。

反方向的问题是编译器不展开。`count_blocks` 中的 `#pragma GCC unroll 16` 要求完全展开内层循环。去掉它，GCC 14.2 生成的 x86 代码不变，clang 18 却不展开 U = 4 的内层循环。此时 `acc[k]` 的下标不是常量，数组只能放在栈上，每块多一次 `ldr x17, [x13, x14]` 与一次 `str x16, [x13, x14]`，下一轮对同一位置的读依赖这次写。源码中的展开量只是一个请求，编译器是否照做要看汇编。

### 常量与代码大小

比较版需要六个广播常量，查表版需要三个。常量越多，循环外的准备代码越长，循环内留给其他值的寄存器越少，NEON u4 的 `movi` 就是这种挤压的结果。展开同样扩大代码：`count_lookup_avx512_u1` 的函数体是 243 字节，u4 是 629 字节，`count_cmp_avx512_u4` 是 864 字节，其主循环 423 字节。GCC 还把每个主循环对齐到 64 字节，前面填充 `nop`，让循环的第一条指令落在取指窗口的起点，循环体跨越的取指窗口数因此最少，代价是函数变长。本实验只有十几个小函数，全部装得进 32 KiB 的指令缓存。在大型程序中，为每种 CPU 和每种展开量各生成一个版本，代码会挤占指令缓存与解码后的 μop 缓存，前端可能先于执行端口成为瓶颈。

### intrinsic 名字不等于一条指令

第 1 章 `sum_bytes_avx512` 最后调用 `_mm512_reduce_add_epi64`。名字中有 reduce，GCC 14.2 却把它展开成 7 条指令（中间穿插了几条无关的整数指令）：

```asm
vextracti64x4 $0x1,%zmm0,%ymm1
vpaddq        %ymm0,%ymm1,%ymm1
vextracti128  $0x1,%ymm1,%xmm0
vpaddq        %xmm1,%xmm0,%xmm0
vpsrldq       $0x8,%xmm0,%xmm1
vpaddq        %xmm1,%xmm0,%xmm0
vmovq         %xmm0,%rbx
```

这是一棵三层的归约树：先把 512 位折成 256 位，再折成 128 位，最后在 128 位内相加两个 64 位 lane，`vmovq` 把结果搬到通用寄存器。它在循环外只执行一次，所以不影响第 1 章的吞吐量。若放进每块执行的循环中，它就是每块 3 条重排（两条提取高半部分，一条字节移位）、3 条加法和 1 条搬运。

## 9.4 用 llvm-mca 的正确姿势

llvm-mca 读一段汇编，用 LLVM 的调度模型模拟它在某个 CPU 上反复执行，报告每轮的周期数、各端口的压力和逐条指令的时间线。本机没有安装 llvm-mca，下面只给出用法与限制，本章没有它的运行结果。

第一步是只提取热循环。`make asm` 生成的 `.s` 文件包含本章全部函数、循环外的准备代码和尾部处理。把整个文件交给 llvm-mca，得到的报告是这些代码按顺序拼成一个"循环"的结果，与任何一个真实循环都无关。正确的做法是在 `.s` 文件中找到 `count_lookup_avx512_u1` 对应的符号，把主循环标签（本机为 `.L3`）到 `jne .L3` 之间的 13 行复制到 `loop.s`。也可以在汇编中用 `# LLVM-MCA-BEGIN` 与 `# LLVM-MCA-END` 两行注释圈出分析范围。

```sh
llvm-mca -mcpu=sapphirerapids -timeline -resource-pressure -iterations=100 loop.s
```

`-mcpu` 必须是目标 CPU。LLVM 是否为某个 CPU 名提供独立的调度模型，取决于 LLVM 的版本，先用 `llvm-mca -mcpu=help` 与对应版本的发布说明确认。`-resource-pressure` 给出每轮每个端口的平均占用，可以直接与 9.2 节的手算对照：查表版的 p0 与 p5 应各约 3.5。

llvm-mca 有三个限制。(i) 它的结论只与调度模型一样准确，模型中某条指令的端口或延迟有误，报告就有误。模型没有覆盖的指令要单独记录，并用测量补充。(ii) 它假设所有 load 命中 L1、所有分支预测正确，不模拟缓存缺失和分支预测失败。(iii) 它以周期为单位，不模拟频率，也不模拟功耗限制与其他系统行为。9.5 节的三个不一致之处中，有两个正好落在 (ii) 与 (iii) 上。在源码中插入 `asm volatile` 形式的分析标记可能改变编译器的优化，插入前后都要比较生成的汇编。

## 9.5 测量：预测与实测

本节报告本机的测量，并逐一对照 9.2 节的预测。

测量环境是 Intel Xeon Gold 5418Y（Sapphire Rapids），GCC 14.2 `-O3`。基准用 `taskset -c 7` 固定在一个核心上，Google Benchmark 每组重复 5 次，表中的时间取 CPU 时间的中位数。机器在测量时有其他用户的负载，绝对时间可能有几个百分点的波动，我们优先报告比例。cycles/block 与指令数来自 `perf stat` 的用户态计数：我们用一个只反复调用被测函数的小驱动程序（不在仓库中），对长度 65536 的输入调用 200000 次，计数除以 200000 × 1024 块。

| 变体 | n = 4096（ns） | n = 65536（ns） | 预测 cycles/block | 实测 cycles/block | 指令/block | 有效频率（GHz） |
|---|---|---|---|---|---|---|
| scalar | 5236 | 446526 | | | | |
| lookup u1 | 88.3 | 1484 | 3.5 | 3.75 | 13.07 | 2.59 |
| lookup u2 | 87.7 | 1415 | 3.5 | 3.56 | 11.58 | 2.59 |
| lookup u4 | 87.2 | 1401 | 3.5 | 3.55 | 10.83 | 2.59 |
| cmp u1 | 140 | 2288 | 6 | 6.24 | 23.08 | 2.79 |
| cmp u2 | 142 | 2225 | 6 | 6.07 | 21.59 | 2.79 |
| cmp u4 | 141 | 2224 | 6 | 6.07 | 20.84 | 2.79 |

从表中可以看出，资源下界给出了正确的量级，查表版 u2、u4 与比较版 u2、u4 都在下界之上 2% 以内，两个 u1 各多出约 0.25 周期。两种长度下每块的时间基本相同，例如 lookup u4 是 87.2 / 64 = 1.36 与 1401 / 1024 = 1.37 ns/block。65536 字节超过 48 KiB 的 L1D，但在 L2 中，访存没有成为瓶颈。测得的指令数比静态计数多不到 0.1 条，多出的部分是函数入口、出口和驱动程序本身。

### 指令更少却不更快

lookup u2 到 u4，每块的指令数从 11.58 降到 10.83，周期数从 3.56 变成 3.55。比较版 u2 到 u4 也一样。展开省掉的是指针加法、比较和分支。瓶颈在 p0 与 p5，而这些整数 μop 可以交给 p1、p6 等其他整数端口执行。要确认这一点，只看周期数不够，需要按端口计数的硬件计数器：

```sh
perf stat -e cycles,instructions,uops_dispatched.port_0,uops_dispatched.port_1,\
uops_dispatched.port_5_11,uops_dispatched.port_6 <被测程序>
```

本机上 lookup u4 每块的 `uops_dispatched.port_0` 是 3.51，与 3.5 个周期中 p0 每周期都忙一致。Sapphire Rapids 的计数器把 p5 与另一个整数端口合在一起计数，`port_5_11` 是 4.20，包含 p5 的约 3.5 与整数运算的一部分。比较版 u4 的 `port_0` 是 6.01，恰好是每块 6 条 `kmovq`。端口计数直接说明了瓶颈在哪里，llvm-mca 的 resource pressure 只能给出模型中的同一个量。

lookup u1 是 3.75 cycles/block，比下界多 0.25。它每块比 u4 多约 1.5 个整数 μop，计数器显示 `port_6` 从 0.85 增加到 1.85，`port_5_11` 从 4.20 增加到 4.70。我们推测其中一部分整数 μop 被分到了 p5，挤占了 shuffle 的周期，但 `port_5_11` 把两个端口合在一起，这个推测无法用现有计数器确认，仍是未解决的问题。

### 周期之比与时间之比

比较版与查表版的周期之比是 6.07 / 3.55 = 1.71，时间之比却是 2224 / 1401 = 1.59。差别来自频率。用 `cycles` 除以 `task-clock` 得到的有效频率，查表版是 2.59 GHz，比较版是 2.79 GHz，两者之比 1.08，正好补上 1.71 与 1.59 之间的差距。两种循环的指令组合不同，处理器给它们的频率也不同。我们没有找到原因，本机的 `perf list` 中也没有可以解释频率选择的计数器。任何以周期为单位的静态模型都预测不了这 8%，比较两种实现时必须同时报告时间与周期。

### 同样的指令，五倍的时间

基准输入从 `{}[],:"abc 123` 这 14 个字符中均匀随机抽取，标点约占 3/7。标量参考在 4096 字节上是 1.28 ns/byte，在 65536 字节上是 6.81 ns/byte，相差 5.3 倍。原因是分支预测：基准每次调用都处理同一份输入，4096 字节的分支序列被预测器记住了，65536 字节的没有。

证据来自 `perf stat`。两种长度下每字节的指令数几乎相同（12.36 与 12.39），周期数却是 3.66 与 19.2。GCC 把六次比较编译成两个依赖数据的条件分支，`branch-misses` 在 4096 字节上是每字节 0.003 次，在 65536 字节上是 0.70 次。llvm-mca 假设分支全部预测正确，对两种长度给出相同的结果，这里需要的证据是 `branch-misses` 计数。基准设计也要注意这一点：重复处理同一份短输入，会让分支密集的实现显得比真实场景更快。

## 测试

`test.cpp` 中每个测试遍历 `count_structural_impls()`，把 12 个原生变体中本机可用的 6 个与标量参考对照。`check_counts` 覆盖：(i) 长度 0 到 200 的每一个值，输入一半取自标点及其行列邻居，与第 4 章的测试分布相同，(ii) 70000 个随机字节，(iii) 997 个字节的全标点输入与无标点输入，(iv) 70000 个 `{`。997 = 64 × 15 + 37，u4 主循环执行 3 轮，剩下的 3 块走逐块循环，u2 剩下 1 块。长度 0 到 200 覆盖了进入 u4 主循环之前 0 到 3 个整块的每一种情形，长输入再进入主循环，因此每个变体的三段路径都被执行到。

`CountGuardPage` 把长度 0 到 300 的输入放在保护页之前，确认主循环与逐块循环的 load 都不越过第 n 个字节。练习测试 `Ch09Exercise.MaskInVector` 复用 `check_counts`，其中 (iv) 的 70000 个 `{` 共 1093 块，用来检查练习中 8 位 lane 计数器是否在溢出前倒出。

```sh
./build/release/labs/09_execution_resources/ch09_test --gtest_filter='Ch09.*'
```

NEON 实现已在 qemu 下验证正确性。9.3 节的 NEON 汇编来自 zig 0.13 自带的 clang 18，本章不给出任何 NEON 性能结论。

## 练习

#### 练习 `mask_in_vector`（推荐）

在 `exercises.cpp` 中实现 `count_mask_in_vector_avx512` 与 `count_mask_in_vector_neon`，契约与 `count_structural` 相同。分类沿用查表版，但计数不经过通用寄存器：每块把分类结果累加到一个按 lane 计数的 8 位向量中，循环结束时再归约。

AVX-512 上可以用 `_mm512_movm_epi8` 把 mask 变成 `0xFF / 0x00` 向量后用 `_mm512_sub_epi8` 累加：8 位回绕下 `acc - 0xFF` 等于 `acc + 1`，所以被选中的 lane 加 1，其余不变。也可以用 merge-masking 的 `_mm512_mask_add_epi8`。

每个 lane 每块至多加 1，至多 255 块后必须倒出一次：`_mm512_sad_epu8(acc, _mm512_setzero_si512())` 把每 8 个字节之和放进一个 64 位 lane，加到一个 64 位累加器上，再把 8 位计数清零。NEON 上不调用 `movemask64`，`vtstq_u8` 的结果本身就是 `0xFF / 0x00` 向量，直接 `vsubq_u8(acc, m)`。一块的四个向量都加到同一个累加器时，每块每个 lane 至多加 4，请算出最多每隔多少块必须倒出一次。

动手前先用 9.2 节的方法写出每块的 μop 与端口，预测它相对 `count_lookup_avx512_u4` 是变快、不变还是变慢。实现后对照汇编（注意 9.3 节 merge-masking 的寄存器复制），再用 `perf stat` 测量。完成后 `Ch09Exercise.MaskInVector` 会从 skipped 变为实际检查。

#### 练习 `spill_hunt`（实践）

在 `x86.cpp` 中仿照 `count_lookup_avx512_u4` 增加 `count_blocks<Lookup, 8>`、`count_blocks<Lookup, 16>` 与比较版的对应包装函数，运行 `make asm`，在主循环中找访问 `(%rsp)` 的指令。向量 spill 的形式是 `vmovdqu64` 或 `vmovdqa64` 与栈地址之间的存取，通用寄存器 spill 的形式是 `mov` 或以栈地址为操作数的 `add`。先预测本例中哪一类寄存器（32 个 zmm、8 个 mask 寄存器、16 个通用寄存器）先耗尽，再看汇编验证。记录每种展开量下主循环中存活的向量寄存器数、mask 寄存器数与通用寄存器数，并解释 spill 出现在哪个展开量。

#### 练习 `ports`（思考）

一个核心有很多执行单元，为什么同一种指令不能每周期并行发射很多条。用 9.2 节的端口表回答：`vpshufb zmm` 每周期最多执行几条，为什么查表版的两条 `vpandd` 却能和它们重叠。再说明除执行端口外，还有哪些资源会限制并发。

#### 练习 `mask_transfer`（思考）

去掉一条 mask 到标量的转换，为什么可能比去掉两条逻辑指令更重要。分两种情形回答：(i) 转换位于关键路径上，结果又要回到向量域参与下一步计算，(ii) 转换不在关键路径上，但它占用的端口是瓶颈。用 9.2 节的比较版说明情形 (ii)：它的 6 条 `kmovq` 与 6 条 `vpcmpeqb` 分别占满 p0 与 p5，只去掉 `kmovq` 能让它变快多少。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 16 项查表 | `_mm512_shuffle_epi8`（`vpshufb`，p5） | `vqtbl1q_u8`（`tbl`） |
| 字节相等比较 | `_mm512_cmpeq_epi8_mask`（`vpcmpeqb`，p5） | `vceqq_u8`（`cmeq`） |
| 按位与后判断非零 | `_mm512_test_epi8_mask`（`vptestmb`，p5） | `vtstq_u8`（clang 生成 `and` + `cmeq`） |
| mask 到通用寄存器 | 隐式 `__mmask64` → `uint64_t`（`kmovq`，p0） | `vgetq_lane_u64`（`fmov` / `umov`） |
| popcount | `std::popcount`（`popcnt`，p1） | `std::popcount`（`cnt` + `uaddlv`） |
| mask 转向量 | `_mm512_movm_epi8` | 比较结果本身就是向量 |
| 8 位计数倒出 | `_mm512_sad_epu8` | `vaddlvq_u8`、`vpadalq_u8` |
| 横向归约 | `_mm512_reduce_add_epi64`（展开为 7 条指令） | `vaddvq_u64` |

## 延伸阅读

- [uops.info](https://uops.info/table.html)：按指令与操作数形式查各微架构的 μop 数、端口、延迟与吞吐量的测量值。9.2 节的端口表取自其中的 Alder Lake-P 一栏。读其论文（Abel, Reineke. uops.info: Characterizing Latency, Throughput, and Port Usage of Instructions on Intel Microarchitectures. ASPLOS 2019）了解这些数字是怎样测出来的。
- [Intel 64 and IA-32 Architectures Optimization Reference Manual](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)：Golden Cove 一章给出前端宽度、执行端口图和各端口的功能单元。
- [llvm-mca 文档](https://llvm.org/docs/CommandGuide/llvm-mca.html)：命令行选项、`LLVM-MCA-BEGIN` 标记的写法，以及文档自己列出的模型限制。
- Agner Fog. [The microarchitecture of Intel, AMD and VIA CPUs](https://www.agner.org/optimize/microarchitecture.pdf)：逐代说明前端、寄存器重命名与寄存器复制消除等机制。读其中关于 μop 缓存与循环对齐的部分。
- [Arm Neoverse 软件优化指南](https://developer.arm.com/documentation/)：按核心型号检索（例如 Neoverse V2 Software Optimization Guide），表中给出每条 A64 指令使用的执行流水线与吞吐量，是在 AArch64 上做 9.2 节估算的依据。
- [perf wiki](https://perf.wiki.kernel.org/index.php/Tutorial)：`perf stat` 与 `perf list` 的用法。`perf list` 列出的事件名因 CPU 而异。
