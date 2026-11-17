# 第 22 章 · 分派、尾部与 SVE

前面各章的每个 kernel 都有标量、AVX-512 与 NEON 三个实现，测试遍历 `*_impls()` 逐个对照。本章把这些实现放进可以安全分派和维护的程序。我们回答四个问题：(i) 跨 ISA 的抽象放在哪一层，(ii) 怎样保证新指令不会在检测之前执行，(iii) 不足一块的尾部有哪些处理方法，各自的代价是什么，(iv) 向量长度在运行时才知道的 SVE 要求改变哪些假设。

载体仍是第 0 章的 `count_equal`。它的契约简单，本章几个实现之间的差别只在尾部。本章还用一个可复现的小实验演示文件级 ISA 选项如何让新指令进入基线代码。

先修：第 0 章（分派与保护页）、第 1 章、第 2 章（mask）、第 4 章、第 5 章（compress）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 契约、声明、`count_equal_impls()`、练习声明 |
| `x86.cpp` | 局部缓冲尾部与 masked load 尾部，AVX-512BW |
| `neon.cpp` | 局部缓冲尾部，NEON |
| `sve.cpp` | 向量长度无关的 `count_equal_sve`，函数级 `target` 属性 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 差分测试、填充值测试、保护页测试、检测一致性测试 |
| `bench.cpp` | 三种尾部策略在 n = 1..127 上的平均耗时 |
| `isolation/` | 22.2 节的实验：`run.sh` 与它编译的几个小文件，不加入 CMake 构建 |

标量参考与"标量尾部"策略不在本章重写，直接通过第 0 章的 `resolve` 取得，所以 `CMakeLists.txt` 写作 `simd_chapter(ch22 DEPENDS ch00 ch01)`。依赖第 1 章是为了练习 `port_a_kernel`。

```sh
cmake --build --preset release --target ch22_test ch22_bench
./build/release/labs/22_portability/ch22_test
labs/22_portability/isolation/run.sh                 # 需要 g++、binutils 与 qemu-x86_64
make aarch64                                         # 交叉编译并在 qemu-aarch64 下运行
qemu-aarch64 -cpu max,sve256=on ./build/aarch64/labs/22_portability/ch22_test
```

## 22.1 抽象放在哪一层

移植一段 SIMD 代码时，最直接的做法是逐条模拟另一个 ISA 的 intrinsic。例如在 NEON 上写一个 `cmpeq_epi8_mask(const uint8_t *p, uint8_t v)`，用四次 `vceqq_u8` 加第 2 章的 `movemask64` 返回 64 位 mask，于是 AVX-512 代码可以几乎原样编译。这种做法帮助移植，因为每个替身都能单独测试。它的问题在于强迫 NEON 每块都产生 x86 的表示：`movemask64` 要 4 次 `vandq_u8`、4 次 `vpaddq_u8` 和一次向量到通用寄存器的搬运，而有些算法根本不需要 64 位 mask。

我们把性能抽象放在算法操作这一层。每个后端在内部用自己的表示，只在结果要交给另一层时才转换。下表用前面各章的函数说明这一点：

| 算法操作 | 前面各章的例子 | AVX-512 内部 | NEON 内部 | 跨层形式 |
|---|---|---|---|---|
| classify_block | 第 4 章 `structural64_*` | 一个 `__mmask64` | 四个 `uint8x16_t` 布尔向量 | 64 位位图 |
| find_first | 第 2 章 `find_first_of_*` | `countr_zero` 作用于 mask | `vmaxvq_u8` 判存在，命中后 `nibble_mask` | 位置 `size_t` |
| emit_positions | 第 2 章 `emit_positions` | `_cvtmask64_u64` 后直接使用 | 每 lane 4 位的重复位 mask（练习 `positions_of`） | 位置数组 |
| compress_selected | 第 5 章 `filter_bytes_*` | `vpcompressb` 直接读 k mask | 每 8 lane 一个 8 位索引查压缩表 | 输出个数 |
| advance_state | 第 6 章 `delta_decode_*` 的 carry | 广播到 16 个 lane 的向量 | 广播到 4 个 lane 的向量 | 一个 `uint32_t` |

表中最右一列是各层之间交换的值。它们都与寄存器宽度无关，所以一个后端改变内部表示时，调用者的代码不变。

逻辑块大小 B 与寄存器宽度 W 是两个量。第 4 章的 `structural64_neon` 用四个 W = 16 的向量分类，再合成一个 B = 64 的位图。这个合并只在调用者需要位图时才划算。只统计个数时，NEON 可以保留四组布尔向量，像第 0 章的 `count_neon` 那样直接累加，省掉合并。API 因此要说明 B 是格式的一部分还是实现细节。`structural64_*` 的签名返回 `uint64_t`，B = 64 写进了接口。`count_structural(Bytes)` 只返回个数，B 是实现细节，后端可以自由选择。

下面的示意代码（不属于本章源文件）写出这种接口的形状：

```cpp
// 示意：每个后端自选摘要类型，只有 to_bitmap 产生跨层的公共表示。
struct Avx512Backend {
  using Summary = __mmask64;                    // 内部保留 k mask
  static Summary classify_block(const std::uint8_t *p);
  static std::uint64_t to_bitmap(Summary s) { return _cvtmask64_u64(s); }
};
struct NeonBackend {
  using Summary = std::array<uint8x16_t, 4>;    // 内部保留向量布尔值
  static Summary classify_block(const std::uint8_t *p);
  static std::uint64_t to_bitmap(const Summary &s);  // 需要时才调用 movemask64
};
```

`to_bitmap` 对 AVX-512 是一次 `kmovq`，对 NEON 是上面那串合并指令。只计数的算法对 NEON 摘要直接求和，从不调用 `to_bitmap`。

## 22.2 分派要在高特性代码之外

分派器本身必须只用基线指令，因为它在检测之前执行。新指令只能出现在检测通过后才会调用的函数里。本书用过两种隔离方式，第 0 章按文件隔离，其余各章按函数隔离：

| | 文件级 ISA 选项（第 0 章） | 函数级 `target` 属性（第 1 章起） |
|---|---|---|
| 写法 | CMake 只给 `avx512.cpp` 加 `-mavx512f -mavx512bw` | 每个函数写 `__attribute__((target("avx512f,avx512bw")))` |
| 范围 | 整个翻译单元，包括其中实例化的 inline 函数、模板与静态初始化 | 只有被标注的函数 |
| 风险 | 头文件 inline 函数的弱定义带着新指令，链接器可能选中它给基线代码用 | lambda 与普通辅助函数不继承属性，用了 intrinsic 就编译失败 |
| 自动向量化 | 文件中所有循环都可能用 AVX-512，包括标量尾部 | 只有被标注函数里的循环 |

两栏的风险方向相反。文件级选项的错误发生在运行时，表现为旧 CPU 上的非法指令（SIGILL）。函数级属性的错误发生在编译期，代价是写法受限。

第 0 章的 `CMakeLists.txt` 是文件级隔离的样子：

```cmake file=../00_environment/CMakeLists.txt
  target_sources(ch00 PRIVATE avx512.cpp)
  # 本文件中被实例化的头文件 inline 函数也按 AVX-512 编译，见 README 第 0.2 节。
  set_source_files_properties(avx512.cpp PROPERTIES COMPILE_OPTIONS "-mavx512f;-mavx512bw")
```

在本机 Debug 构建中，`nm -C` 显示 `avx512.cpp.o` 含有弱符号（nm 类型 `W`）`std::popcount<unsigned long>`、`std::__popcount<unsigned long>` 与 `std::bit_cast<char, unsigned char>`。C++ 的单一定义规则（ODR）允许每个翻译单元各有一份 inline 函数的定义，前提是它们等价。链接器认为它们等价，只保留其中一份。按不同 ISA 编译的两份在源码上等价，在机器码上不等价。第 0 章的其他文件没有实例化这些函数，所以 `ch00` 本身没有冲突。

我们用 `isolation/` 中的三个小文件构造冲突。头文件定义一个调用 `std::popcount` 的 inline 函数：

```cpp file=isolation/popcount_sum.hpp
// main.cpp 与 wide.cpp 都会实例化这个 inline 函数和它调用的 std::popcount。
inline int popcount_sum(const std::uint64_t *p, std::size_t n) {
  int s = 0;
  for (std::size_t i = 0; i < n; ++i) {
    s += std::popcount(p[i]);
  }
  return s;
}
```

`wide.cpp` 带 `-mavx512f -mavx512bw` 编译，其中的 `wide_kernel` 调用 `popcount_sum`。`main.cpp` 按基线编译，它自己也调用 `popcount_sum`，只在检测通过后才调用 `wide_kernel`：

```cpp file=isolation/main.cpp
  const std::uint64_t data[4] = {1, 3, 7, 15};
  // 基线路径：直接调用 popcount_sum，不经过 wide_kernel。
  int s = popcount_sum(data, 4);
  if (__builtin_cpu_supports("avx512bw")) {
    s += wide_kernel(data, 4);
  }
```

`run.sh` 以 `-O0` 编译（Debug 构建中 inline 函数不内联，每个翻译单元各生成一份弱定义），按不同顺序链接，再用 `qemu-x86_64` 模拟两种旧 CPU 运行。Penryn 没有 POPCNT 指令，Nehalem 有 POPCNT 但没有 AVX。两者都不支持 AVX-512，所以 `wide_kernel` 从不执行，正确输出是 1 + 2 + 3 + 4 = 10。本机 GCC 14.2、qemu 10.0 上的结果：

| 链接顺序 | 最终程序中 `std::__popcount` 的实现 | Penryn | Nehalem |
|---|---|---|---|
| `wide.o main.o` | `popcnt` 指令 | SIGILL（退出状态 132） | 10 |
| `main.o wide.o` | 调用 `__popcountdi2` | 10 | 10 |
| `wide_attr.o main.o` | 调用 `__popcountdi2` | 10 | 10 |

第一行就是风险的实例。`-mavx512f -mavx512bw` 在 GCC 中连带打开 POPCNT，`wide.o` 中的 `std::__popcount` 因此是一条 `popcnt`。链接器保留了先遇到的这一份，于是 `main` 的基线路径在检测失败的机器上执行了它。交换链接顺序就恢复正常，这说明结果取决于链接器的选择，源码没有错误可查。

同一程序在 `-O2` 下不出现弱符号，因为 `popcount_sum` 被内联进了每个调用者。风险是否落地取决于优化选择，规则本身不变：同一个 inline 函数只要在按不同 ISA 编译的翻译单元中各有一份，就可能出错。

第三行把 `wide.cpp` 换成函数级属性：

```cpp file=isolation/wide_attr.cpp
// 本文件不加 ISA 选项，只有 wide_kernel 带 target 属性。
__attribute__((target("avx512f,avx512bw"))) int wide_kernel(const std::uint64_t *p,
                                                              std::size_t n) {
  return popcount_sum(p, n);
}
```

`wide_attr.o` 中 `popcount_sum` 的弱定义按基线编译，链接器选哪一份都安全。在 `-O0` 下，`wide_kernel` 调用的是这份基线代码，结果正确但没有用上 `popcnt`。在 `-O2` 下 GCC 把 `popcount_sum` 内联进 `wide_kernel`，内联后的代码按 `wide_kernel` 的属性编译，循环中出现了 `popcnt`。基线函数可以内联进高特性函数，反方向不行。反方向内联会把 AVX-512 指令放进检测之前就会执行的基线代码，所以 GCC 拒绝这样内联。普通函数保持为一次调用，`always_inline` 函数则编译报错，下面变体 2 的错误就是这一种。

函数级属性的限制在编译期暴露。`isolation/lambda.cpp` 有三个变体，区别只在辅助函数 `add1` 的写法：

```cpp file=isolation/lambda.cpp
__attribute__((target("avx512f,avx512bw"))) void add_one(char *p) {
#if VARIANT == 1
  // lambda 的函数调用运算符是另一个函数，不继承外层的 target 属性。
  auto add1 = [](__m512i x) { return _mm512_add_epi8(x, _mm512_set1_epi8(1)); };
#endif
  _mm512_storeu_si512(p, add1(_mm512_loadu_si512(p)));
}
```

GCC 14.2 对变体 1（lambda）与变体 2（`always_inline` 的普通 inline 函数）都报告 `inlining failed in call to 'always_inline' '_mm512_add_epi8': target specific option mismatch`。变体 3 给辅助函数加上同样的 `target` 属性，编译通过。`always_inline` 只决定辅助函数能否内联进调用者，辅助函数自身的函数体仍按基线检查，其中的 intrinsic 因此无法内联。不含 intrinsic 的普通辅助函数（例如 `popcount_sum`）没有这个问题，它内联后自动获得调用者的 ISA。本书各章的写法由此而来：用到 intrinsic 的辅助函数都带同样的属性，target 函数内不写 lambda。

x86 上手动检测 AVX-512 要查两件事：(i) CPUID 报告处理器实现了 AVX-512F 与 AVX-512BW，(ii) 操作系统在上下文切换时保存 opmask 与 512 位寄存器状态，这由 `XGETBV` 读出的 XCR0 寄存器中 SSE、YMM、opmask、ZMM_Hi256、Hi16_ZMM 五个状态位表示，它们是第 1、2、5、6、7 位，所以检查写作 `(xcr0 & 0xE6) == 0xE6`。只看 CPUID 时，在不保存这些状态的操作系统上程序会出错。

`cpu::avx512bw()` 调用的 `__builtin_cpu_supports` 两者都查。GCC 文档只写它报告"运行时 CPU 是否支持该特性"，检查 XCR0 这一点要看它的实现：GCC 的 `gcc/common/config/i386/cpuinfo.h` 中，AVX-512 各特性位只在 XCR0 的五个状态位全部置位时才设置。

还有三条边界要守住。基线 dispatcher 不能被全局 `-march=native` 污染，否则编译器可以在分派器、检测代码和标量后备路径中使用 AVX-512，程序在检测之前就可能 SIGILL。LTO 与跨翻译单元内联可能把函数体移到预期边界之外，本工程顶层 `CMakeLists.txt` 关闭了 LTO，本章没有做 LTO 实验。最后，后备路径要在不支持目标扩展的环境中实际运行一次。本机用 `qemu-x86_64`（默认 CPU 模型不支持 AVX-512）运行 Release 构建的 `ch22_test`，`count_equal_impls()` 只含 `scalar`，测试全部通过，没有 SIGILL。

Arm 上的可选扩展用操作系统提供的硬件能力位检测。Linux 上是 `getauxval(AT_HWCAP)` 的 `HWCAP_SVE` 位，SVE2 在 `AT_HWCAP2` 的 `HWCAP2_SVE2` 位。编译期宏 `__ARM_FEATURE_SVE` 只说明编译器被告知目标支持 SVE，不说明运行程序的机器支持。`cpu::sve()` 在 `HWCAP_SVE` 未定义时返回 false。本工程的 AArch64 构建用 zig 0.13 自带的 musl 头文件，其中 `<sys/auxv.h>` 包含的 `bits/hwcap.h` 定义了 `HWCAP_SVE (1 << 22)`，所以检测有效。

## 22.3 尾部是算法的一部分

`n` 不是块宽的倍数时，最后不足一块的字节要另行处理。尾部策略决定了函数会不会越界读、结果对不对、短输入有多快。三种策略共用同一个主循环，以 `count_equal_tail_buffer_avx512` 为例：

```cpp file=x86.cpp
  const __m512i needle = _mm512_set1_epi8(static_cast<char>(value));
  std::size_t count = 0, i = 0;
  for (; n - i >= 64; i += 64) {
    const __mmask64 eq = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p + i), needle);
    count += static_cast<std::size_t>(std::popcount(_cvtmask64_u64(eq)));
  }
```

循环结束时 `r = n - i` 落在 0..63。主循环只读完整位于 `[p, p + n)` 内的块，这部分与第 0 章相同。

**策略一：标量尾部。** 第 0 章的 `count_avx512` 用一个逐字节循环处理剩下的 `r` 个字节，本章在 `count_equal_impls()` 中直接引用它，名为 `tail_scalar_avx512`。这是全书的默认做法，最容易证明正确。它的代价是短输入走一个最多 63 次的循环。另外，第 0 章的文件级选项让 GCC 用 AVX-512 与 AVX2 把这个"标量"循环再自动向量化了一次，所以二进制中它不是纯标量代码。

**策略二：局部缓冲。** 把剩余字节复制到一个已初始化的 64 字节局部数组，对数组做一次整块比较：

```cpp file=x86.cpp
  if (r != 0) {
    // 缓冲全部初始化为 0，只把 r 个有效字节复制进来，读缓冲不会越过输入。
    alignas(64) std::uint8_t buf[64] = {};
    std::memcpy(buf, p + i, r);
    const __mmask64 eq = _mm512_cmpeq_epi8_mask(_mm512_load_si512(buf), needle);
    // 填充字节同样参与比较。value == 0 时它们全部命中，valid 只保留前 r 个 lane。
    const std::uint64_t valid = (std::uint64_t{1} << r) - 1;
    count += static_cast<std::size_t>(std::popcount(valid & _cvtmask64_u64(eq)));
  }
```

`memcpy` 只读 `r` 个输入字节，整块 load 读的是 `buf`，所以没有越界。比较结果覆盖全部 64 个 lane，其中后 `64 - r` 个是填充值。`valid` 的低 `r` 位为 1，与比较结果相与后只剩真实输入的位。`r < 64`，所以移位不会溢出。

填充值也会被分类。设 `n = 70`、输入中没有 0、`value = 0`。主循环处理字节 0..63，尾部 `r = 6`，`buf` 的后 58 个字节是填充的 0。不用 `valid` 时，这 58 个 lane 全部命中，结果是 58 而不是 0。用了 `valid = 0x3F` 后，只看前 6 个 lane，结果是 0。换一个填充值也不能根治：任何填充值都是某个 `value` 的合法匹配。

依赖数据的分类更难处理，例如"不是空白字符"这类取反的谓词会把填充的 0 判为命中，多字节状态机会把填充字节当作输入推进状态。所以 `valid` 必须参与，跨块状态也只能用真实输入更新。

NEON 版本的结构相同，`valid` 是向量形式的布尔值：

```cpp file=neon.cpp
    std::uint8_t buf[16] = {};
    std::memcpy(buf, p + i, r);
    // valid 是向量形式的布尔值：lane j < r 时为 0xFF，其余为 0x00。
    const uint8x16_t lane = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
    const uint8x16_t valid = vcltq_u8(lane, vdupq_n_u8(static_cast<std::uint8_t>(r)));
    const uint8x16_t matched = vandq_u8(vceqq_u8(vld1q_u8(buf), needle), valid);
    count += vaddvq_u8(vshrq_n_u8(matched, 7));
```

`vcltq_u8` 把 lane 编号 0..15 与 `r` 比较。例如 `r = 3` 时 `valid` 为 `FF FF FF 00 ... 00`，与比较结果相与后，后 13 个 lane 无论填充值是什么都为 0。这与 22.1 节一致：NEON 后端把条件留在向量里，从不生成位图。

**策略三：masked load。** AVX-512 的 `_mm512_maskz_loadu_epi8(k, p)`（指令 `vmovdqu8` 带 zero-masking）只读 mask `k` 中为 1 的 lane 对应的字节，其余 lane 置 0。`_cvtu64_mask64` 把一个 `uint64_t` 搬进 k 寄存器（`kmovq`），与策略二中的 `_cvtmask64_u64` 方向相反：

```cpp file=x86.cpp
    const __mmask64 valid = _cvtu64_mask64((std::uint64_t{1} << r) - 1);
    // 只访问 valid 为 1 的字节。其余 lane 不读内存、不产生异常，在 x 中为 0。
    const __m512i x = _mm512_maskz_loadu_epi8(valid, p + i);
    // 比较也带 valid：value == 0 时，被置零的 lane 不能算作命中。
    const __mmask64 eq = _mm512_mask_cmpeq_epi8_mask(valid, x, needle);
```

这个策略成立的依据是 Intel 规定的内存异常抑制（memory fault suppression）：对 `vmovdqu8` 这类带 mask 的 AVX-512 访存指令，mask 位为 0 的元素不产生内存异常。指令的地址范围是 `[p + i, p + i + 64)`，可以越过输入末尾，被 mask 掉的部分即使落在不可访问页上也不会触发 SIGSEGV。例如 `n = 100`、输入贴在页尾时，尾部 `r = 36`，指令的地址范围越过页尾 28 字节，`valid` 的高 28 位为 0，保护页测试通过。

zero-masking 把无效 lane 置零，所以比较仍要带 `valid`。这与策略二的填充问题相同，只是填充值由硬件决定。`_mm512_mask_cmpeq_epi8_mask(valid, ...)` 在 `valid` 为 0 的位上直接输出 0，GCC 把它编译成一条带 `{k1}` 的 `vpcmpeqb`。本例 masked load 的元素粒度是字节。`vmovdqu8` 与 `vmovdqu16` 需要 AVX-512BW，`vmovdqu32` 与 `vmovdqu64` 只需要 AVX-512F。NEON 没有对应的 masked load，这是 NEON 后端只实现策略二的原因。

三种策略之外还有两种常见写法，它们的前提更强。第一种是普通整块 load 越过末尾，再把无效 lane 清零。清零发生在 load 之后，越界访问已经发生，可能已经触发 SIGSEGV。即使地址所在的页可读，例如没有跨过 4096 字节边界，语言与 API 契约也不允许读对象之外的字节，ASan 会报告 heap-buffer-overflow。

第二种是重叠最后一个完整块：从 `p + n - 64` 再读一整块，只统计其中尚未处理过的 lane。还用 `n = 70`。主循环处理字节 0..63，重叠块覆盖字节 6..69，其中 6..63 已经计数，只能保留 lane 58..63，即 mask 的高 6 位。一般地，重叠块的 lane `64 - r` 到 63 是新字节，统计前把比较结果与 `~((std::uint64_t{1} << (64 - r)) - 1)` 相与，`r = 6` 时这个 mask 是 `0xFC00000000000000`。这个技巧要求 `n >= 64`，`n = 40` 时 `p + n - 64` 指向输入之前。

重叠部分被处理两次，所以只有处理两次与处理一次结果相同的操作才能直接重叠。查找第一个匹配满足这一点。逐元素变换写到另一个缓冲区（`out[i] = f(in[i])`，`out` 与 `in` 不重叠）也满足，重叠位置只是被写入两次相同的值。计数、按顺序追加输出（例如第 5 章的 `filter_bytes_*` 与第 2 章的位置数组）和推进跨块状态不满足，重叠位置必须像上面那样用 mask 排除。原地变换（`out == in`）同样不满足，第二次读到的已经是变换后的字节。

### 测量

`bench.cpp` 对每个实现测两组：每次迭代把 n = 1..127 各调用一次，按顺序或按固定种子打乱的顺序，报告平均每次调用的耗时。本机共 8 组。环境：Intel Xeon Gold 5418Y，GCC 14.2 Release，`taskset` 固定到一个核，每组 10 次重复并随机交错，下表是中位数。机器上有其他用户的负载（load average 约 5 到 7，共 96 个逻辑核），两轮测量的中位数相差不超过 1%。

| 实现 | 顺序（ns/调用） | 打乱（ns/调用） |
|---|---|---|
| `scalar`（第 0 章 `count_scalar`） | 34.4 | 32.0 |
| `tail_scalar_avx512` | 12.5 | 12.2 |
| `tail_buffer_avx512` | 12.8 | 12.8 |
| `tail_masked_avx512` | 2.64 | 2.71 |

masked load 尾部比另外两种 AVX-512 策略快约 4.5 至 4.9 倍。局部缓冲没有比标量尾部快。`perf stat` 显示 `tail_buffer_avx512` 的 `ld_blocks.store_forward` 事件约为每次调用一次，另外两种策略几乎为 0。`memcpy` 用若干次窄 store 写 `buf`，随后的 64 字节 load 跨越这些 store，无法从 store buffer 直接取得数据（store forwarding 失败），要等它们写入缓存。打乱顺序让 `scalar` 快了约 7%，另外三种的变化在 3% 以内。我们不从中得出分支预测的结论。

## 22.4 SVE/SVE2：向量长度由实现决定

SVE（Scalable Vector Extension）的向量长度不是 ISA 的常量。硬件实现的长度在 128 到 2048 位之间。最初的规范允许 128 的任意倍数，Arm 后来修订架构，只允许 2 的幂。操作系统还可以为进程设置更短的长度。程序在运行时用 `svcntb()` 读出每个向量有多少字节。同一份机器码要在所有长度上正确运行，这种写法称为向量长度无关（vector-length agnostic）编程。代码中不出现 16、64 这样的块宽常量，每轮前进 `svcntb()` 字节。典型循环用 predicate 表示"本轮哪些元素有效"，下面是伪代码：

```text
i = 0
while i < n:
    pg = positions(i + lane_index < n)        // whilelt 生成
    x  = load_under_predicate(pg, input + i)  // 无效元素不访问内存
    y  = transform(x)
    store_under_predicate(pg, output + i, y)
    i += runtime_lane_count                   // svcntb()
```

循环中没有单独的尾部。最后一轮的 `pg` 只在前 `n - i` 个 lane 为真，其余各轮全为真。22.3 节的策略三在 SVE 中成了每一轮的默认写法。

`count_equal_sve` 是这段伪代码的计数版本：

```cpp file=sve.cpp
SIMD_TARGET_SVE std::size_t count_equal_sve(const std::uint8_t *p, std::size_t n,
                                            std::uint8_t value) {
  std::uint64_t count = 0;
  for (std::size_t i = 0; i < n; i += svcntb()) {
    // lane j 有效当且仅当 i + j < n。除最后一轮外 pg 全为真。
    const svbool_t pg = svwhilelt_b8_u64(i, n);
    // 无效 lane 不访问内存，在 x 中为 0。
    const svuint8_t x = svld1_u8(pg, p + i);
    // 比较带 pg，结果在无效 lane 上为假。cntp 数出 pg 范围内为真的 lane。
    count += svcntp_b8(pg, svcmpeq_n_u8(pg, x, value));
  }
  return count;
}
```

`svwhilelt_b8_u64(i, n)` 生成字节粒度的 predicate，lane j 为真当且仅当 `i + j < n`。`svld1_u8(pg, ...)` 是带 predicate 的连续 load，无效 lane 不访问内存并置零。`svcmpeq_n_u8(pg, x, value)` 与 22.3 节的 masked load 一样带上 `pg`，置零的无效 lane 因此不会在 `value = 0` 时命中。`svcntp_b8` 数出两个 predicate 同为真的 lane 数，作用相当于 popcount。

同一份机器码在不同向量长度下执行不同的轮数。设 `n = 70`。向量长度 128 位时每轮 16 字节，循环执行 5 轮，最后一轮 `i = 64`，`pg` 只有前 6 个 lane 为真。256 位时执行 3 轮（`i = 0, 32, 64`）。512 位时执行 2 轮，第二轮同样只有 6 个有效 lane。我们在 qemu 下以 128、256、512 与 2048 位向量长度运行全部测试，`Ch22.SveVectorLength` 依次打印 16、32、64、256 字节，所有测试通过，包括保护页测试。2048 位要同时设置 `sve-default-vector-length=256`，因为 qemu 用户模式的默认长度是 64 字节。这只验证正确性，不提供任何 SVE 性能信息。

`sve.cpp` 用函数级属性，不用文件级选项，理由与 22.2 节相同。属性写成 `target("sve,fullfp16")`：

```cpp file=sve.cpp
#if defined(__clang__)
// zig 0.13 的驱动向编译器显式传入每个 CPU 特性的开关，其中包括 -fullfp16。
// LLVM 中 SVE 依赖 FullFP16，只写 "sve" 时 SVE 会被连带关闭，所以两者一起写。
#define SIMD_TARGET_SVE __attribute__((target("sve,fullfp16")))
```

只写 `target("sve")` 时，zig 0.13 自带的 clang 18 在后端报错（`Scalarization of scalable vectors is not supported`）。生成的 LLVM IR 中，函数的特性列表同时含有 `+sve` 与 `-fullfp16`，后者来自 zig 驱动传入的完整特性列表。把整个文件用 `-mcpu=generic+sve` 编译同样可行，但那是文件级隔离。我们没有在 zig 之外的 clang 上验证单写 `"sve"` 的情形。GCC 的写法是 `target("+sve")`，本工程没有 AArch64 GCC，`sve.cpp` 中这一支未经编译。

`count_equal_impls()` 只在 `cpu::sve()` 为真时加入 `sve`。qemu 的 `-cpu max,sve=off` 与 `-cpu cortex-a57` 下 `HWCAP_SVE` 为 0，实现列表中没有 `sve`，测试照常通过。

逐元素的计数与转换容易写成向量长度无关的形式，其他算法则要重新检查假设。三类假设最常见：

- (i) 固定大小的字节表，例如 64 字节的 `vpermb` 表或 NEON `vqtbl4q_u8` 的 64 字节表。SVE 的 `svtbl` 只在一个向量内查表，向量长度 128 位时只装得下 16 项。第 4 章的 16 项 nibble 表在任何向量长度下都装得下，用 0..15 的索引查第一个 128 位段即可。
- (ii) 64 位紧凑 mask，例如第 2 章的 `emit_positions` 与第 5 章的压缩表。向量长度 2048 位时一个向量有 256 个字节 lane，`uint64_t` 装不下。SVE 与 SVE2 的 `compact` 指令也只支持 32 位与 64 位元素。
- (iii) 跨整个向量的 prefix，例如第 6 章的 doubling，层数是 log2 lane 数，随向量长度变化。

应对办法有三种：保留固定的逻辑子块（例如每次只用 128 位），换一种表示（例如在 predicate 上直接计数而不转成位图），或专门设计 scalable 算法。SVE 不是更宽的 NEON。移植时要区分哪些假设来自算法，哪些来自寄存器大小。

SVE2 在 SVE 之上补充了整数、位操作与字符匹配等指令，例如逐字节集合匹配的 `svmatch`。具体指令要逐条查 Arm 的手册，检测用 `HWCAP2_SVE2`。

## 测试

`test.cpp` 中每个测试遍历 `count_equal_impls()`。本机 x86 上的实现是 `scalar`、`tail_scalar_avx512`、`tail_buffer_avx512` 与 `tail_masked_avx512`，qemu-aarch64 上是 `scalar`、`tail_scalar_neon`、`tail_buffer_neon`，SVE 可用时另有 `sve`。

- `Ch22.LengthsOffsetsAndNeedles` 与 `std::count` 做差分测试。长度取 0..129 全部，跨过 16 与 64 字节块边界，再加 255、256、257、1000，这样 `r` 取遍 0..63，SVE 在 128 位下也有完整轮与部分轮。偏移取 0、1、31、63。全 0、全 255、随机三种分布各配 0、127、128、255 四个 needle，0 是缓冲策略的填充值。
- `Ch22.FillValueIsNotCounted` 对长度 0..129 的全 1 输入统计 0 字节，期望 0。缓冲策略或 masked load 漏掉 `valid` 时，每个 `r > 0` 的长度都会多数出填充的 lane。
- `Ch22.GuardPage` 让输入贴在不可访问页之前，长度 0..129。策略三与 SVE 的 load 地址越过页尾，这个测试检查被 mask 掉的元素确实没有访问内存。
- `Ch22.ImplsFollowDetection` 检查实现列表与检测结果一致：`cpu::avx512bw()` 为假时列表中没有 AVX-512 实现，`cpu::sve()` 为假时没有 `sve`。
- `Ch22.SveVectorLength` 只在 SVE 可用时运行，打印 `svcntb()`，并检查它是 16 的倍数且在 16..256 之间。

AddressSanitizer 与保护页互补，但对 masked load 只有保护页有效。本机 GCC 14.2 的 ASan 不检查 `_mm512_maskz_loadu_epi8`：一个小实验对 10 字节的堆对象做 mask 全 1 的 masked load，ASan 没有报告，同一地址的普通 `_mm512_loadu_si512` 报告了 heap-buffer-overflow。所以 masked load 的 mask 是否正确，靠差分测试与保护页测试检查。

本机 Release 构建约 0.02 秒，ASan/UBSan 的 Debug 构建约 0.15 秒，qemu-aarch64 下约 0.1 秒。

## 练习

#### 练习 `port_a_kernel`（推荐）

在 `exercises.cpp` 中实现 `lower_ascii_available` 与 `resolve_lower_ascii`，把第 1 章的 `lower_ascii` 接入第 0 章式的分派。`automatic` 依次尝试 `avx512`、`neon`，都不可用时返回 `ch01::lower_ascii_scalar`。强制选择不可用的后端（包括对本 kernel 无意义的 `autovec` 和未知枚举值）抛出 `std::invalid_argument`。写法可以照抄第 0 章 `dispatch.cpp` 中的 `available` 与 `resolve`。x86 后端的可用性要用 `cpu::avx512bw()` 判断，并且只在 `defined(__x86_64__) && !defined(SIMD_NO_NATIVE)` 时引用 `ch01::lower_ascii_avx512`，否则在 AArch64 上链接失败。完成后 `Ch22Exercise.PortAKernel` 会从 skipped 变为实际检查。再用 `qemu-x86_64` 运行一次测试，确认 `avx512` 被拒绝而 `automatic` 回到标量。

#### 练习 Q22.1 `compile_vs_run`（思考）

为什么编译期支持 AVX-512 不等于当前运行环境支持？

提示：编译器能生成指令，只说明工具链支持。执行还要求 CPU 实现这些指令，操作系统开启并保存相应的寄存器状态（XCR0），进程环境（虚拟机、模拟器）也没有屏蔽它们。22.2 节的 Penryn 实验中，二进制里有 `popcnt`，模拟的 CPU 没有。检测代码本身也要保持基线兼容。

#### 练习 Q22.2 `false_match`（思考）

尾部缓冲填零后，什么时候仍会产生虚假匹配？

提示：查找或统计 0 字节时，填充的 0 直接成为匹配，22.3 节 `n = 70` 的例子多数出 58 个。取反的谓词（"不是空白"）、范围判断（"小于 0x20"）与多字节状态机也会把填充值当作有效输入。解决办法是比较结果与 valid mask 相与，并只用真实输入更新跨块状态。

#### 练习 `sve_port`（延伸）

在 `sve.cpp` 中仿照 `count_equal_sve` 写 `lower_ascii_sve`，签名与 `ch01::LowerFn` 相同（`void(Bytes in, MutableBytes out)`）。每轮的步骤是：`svwhilelt_b8_u64` 生成 predicate `pg`，`svld1_u8` 读入 `x`，`svsub_n_u8_x(pg, x, 'A')` 得到 `t`，`svcmple_n_u8(pg, t, 25)` 得到大写字母的 predicate `upper`，`svorr_n_u8_m(upper, x, 0x20)` 只在 `upper` 为真的 lane 上或 `0x20`，最后 `svst1_u8` 带 `pg` 写回。判断与第 1 章的 `is_upper` 相同：`x - 'A'` 按无符号回绕后不超过 25，当且仅当 `x` 在 `'A'..'Z'` 中。用 `qemu-aarch64 -cpu max,sve128=on`、`sve256=on`、`sve512=on` 分别运行与 `ch01::lower_ascii_scalar` 的差分测试，并加一个输出贴保护页的测试。写出你的实现中不依赖向量长度的理由。

#### 练习 `highway`（延伸）

用 [Highway](https://github.com/google/highway) 为 `count_equal` 写第四个版本，不加入本工程的构建。比较四个方面：(i) API，Highway 用 `ScalableTag<uint8_t>` 与 `Lanes(d)` 表示运行时的 lane 数，(ii) 生成的 AVX-512 与 SVE 汇编，(iii) 尾部，读 Highway 文档中关于 `LoadN` 与 `FirstN` 的部分，与本章三种策略对照，(iv) 在本机上与 `tail_masked_avx512` 的耗时，按第 0 章的记录卡写明条件。

## 本章 intrinsic

| 操作 | AVX-512 | NEON | SVE |
|---|---|---|---|
| 每轮字节数 | 固定 64 | 固定 16 | `svcntb()` |
| 生成有效 lane 的条件 | `_cvtu64_mask64((std::uint64_t{1} << r) - 1)` | `vcltq_u8(lane, vdupq_n_u8(r))` | `svwhilelt_b8_u64(i, n)` |
| 只读有效元素 | `_mm512_maskz_loadu_epi8` | 无，复制到局部缓冲 | `svld1_u8(pg, p)` |
| 带条件的比较 | `_mm512_mask_cmpeq_epi8_mask` | `vceqq_u8` 后 `vandq_u8` | `svcmpeq_n_u8(pg, x, v)` |
| 计数 | `std::popcount` 作用于 mask | `vshrq_n_u8` 后 `vaddvq_u8` | `svcntp_b8` |
| mask 与整数互转 | `_cvtmask64_u64` / `_cvtu64_mask64` | 不需要 | 不需要 |

三列的差别集中在第二、三行。AVX-512 把条件放在 k mask 中，NEON 放在向量中，SVE 放在 predicate 中。AVX-512 与 SVE 能让 load 本身跳过无效元素，NEON 不能。

## 延伸阅读

- [GCC x86 Built-in Functions](https://gcc.gnu.org/onlinedocs/gcc/x86-Built-in-Functions.html)：`__builtin_cpu_supports` 与 `__builtin_cpu_init` 的接口与特性名。对照 GCC 源码 [`gcc/common/config/i386/cpuinfo.h`](https://github.com/gcc-mirror/gcc/blob/releases/gcc-14/gcc/common/config/i386/cpuinfo.h) 中的 `get_available_features`，看 XCR0 检查如何决定 AVX 与 AVX-512 特性位。
- [GCC Common Function Attributes](https://gcc.gnu.org/onlinedocs/gcc/Common-Function-Attributes.html) 中的 `target` 与 `always_inline`，以及 [x86 Function Attributes](https://gcc.gnu.org/onlinedocs/gcc/x86-Function-Attributes.html)：属性的语法与内联规则。
- [Intel 64 and IA-32 Architectures Software Developer Manuals](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)：第 1 卷 AVX-512 一章中关于 opmask 与 memory fault suppression 的段落，第 2 卷 `VMOVDQU8` 条目，第 1 卷 XSAVE 一章中 XCR0 各位的含义。
- [Intel Architecture Instruction Set Extensions Programming Reference](https://www.intel.com/content/dam/develop/external/us/en/documents/319433-024-697869.pdf)：AVX-512 引入时的说明，含"mask 位为 0 的元素不产生内存异常"的原始表述。
- [Arm C Language Extensions for SVE](https://arm-software.github.io/acle/main/acle.html)：`svwhilelt`、`svld1`、`svcntp` 与 `svcntb` 的定义，以及 sizeless 类型的规则。Linux 内核文档 [SVE support](https://docs.kernel.org/arch/arm64/sve.html) 说明 `HWCAP_SVE` 与进程向量长度的设置。
- [Highway](https://github.com/google/highway)：围绕运行时 lane 数设计的可移植 SIMD 库，读 README 与 `quick_reference.md` 中关于分派和尾部的部分。
- Daniel Lemire 与 Robert Clausecker 的 [Transcoding Unicode Characters with AVX-512 Instructions](https://arxiv.org/abs/2212.05098)：用 masked load/store 处理尾部的生产实践。
