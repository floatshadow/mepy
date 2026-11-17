# 第 0 章 · 建立可信的实验环境

后面每一章都会写出"SIMD 版本正确，并且比标量快 k 倍"这类结论。本章建立支撑这类结论的工具：一个契约明确的小函数 `count_equal`，它的三种基线与两种原生实现，运行时分派（dispatch），一组差分测试（differential testing）与保护页（guard page）测试，一个防止优化器删除被测工作的基准（benchmark），以及一张实验记录卡。函数本身很简单，难点在于确认测到的东西就是想测的东西。

本章还演示一种 ISA 隔离方式：每个后端放在自己的翻译单元（translation unit）中，ISA 编译选项只加在该文件上。其余各章改用函数级 `__attribute__((target(...)))`，第 22 章比较两种做法。

先修：C++20，会用 CMake 与命令行。

## 本章代码

| 文件 | 内容 |
|---|---|
| `count_equal.hpp` | 契约、`simd::Backend`、`simd::resolve`、`simd::count_equal` 与各后端声明 |
| `scalar.cpp` | 关闭自动向量化（auto-vectorization）的标量基线 `count_scalar` |
| `autovec.cpp` | 源码相同、允许自动向量化的 `count_autovec` |
| `avx512.cpp` | AVX-512F+BW 实现，只有这个文件带 `-mavx512f -mavx512bw` |
| `neon.cpp` | NEON 实现，只在 AArch64 上编译 |
| `dispatch.cpp` | `name`、`available`、`best_backend`、`resolve`、`count_equal` |
| `main.cpp` | `simd_demo`：按命令行参数选后端，统计一个短字符串中的逗号 |
| `test.cpp` | 各后端与 `std::count` 的差分测试，以及分派测试 |
| `guard_page_test.cpp` | 输入末尾紧贴不可访问页的测试，只在 Unix 上编译 |
| `bench.cpp` | Google Benchmark 基准 `ch00_bench` |
| `CMakeLists.txt` | 每个后端一个翻译单元，按文件设置编译选项 |

```sh
cmake --preset release
cmake --build --preset release --target ch00_test simd_demo
./build/release/labs/00_environment/ch00_test
./build/release/labs/00_environment/simd_demo          # 自动选择后端
./build/release/labs/00_environment/simd_demo scalar   # 强制选择后端
```

## 0.1 契约与三种基线

一切比较都以契约（contract）为准。契约是写在函数声明旁的注释，规定输入范围、输出含义和不要求什么。标量、自动向量化与手写 SIMD 实现都必须满足同一份契约，测试也按它判定对错。下面是 `count_equal` 的契约：

```cpp file=count_equal.hpp
// 返回 [p, p+n) 中等于 value 的字节数，只读取这 n 个字节。
// n=0 时允许 p=nullptr；输入无需对齐或 padding。每次调用都经过 resolve。
std::size_t count_equal(const std::uint8_t *p, std::size_t n, std::uint8_t value,
                        Backend backend = Backend::automatic);
```

契约有三层含义。输出是计数，实现不能改成只回答"是否存在"。读取范围是 `[p, p+n)`，实现不能读第 `n` 个字节之后的内存，也不能要求调用者在末尾补 padding。契约对任何长度都一样，它只规定返回值，不规定内部怎么算。所以 `n = 3` 与 `n = 1 << 20` 走的代码路径可以不同（前者全部走标量尾部，后者主要走 SIMD 主循环），返回值都必须等于区间中 `value` 的个数。

例如输入 `{'a', ',', 'b', ',', 0}`、`value = ','` 时结果是 2，`value = 0` 时结果是 1。`simd_demo` 打印的就是前一个例子。

我们用三种基线回答三个不同的问题：

| 基线 | 本章中的代码 | 回答的问题 |
|---|---|---|
| 朴素标量：照契约直接写出的循环 | 测试中的 `std::count`（参考实现） | 正确结果是什么 |
| 经过合理优化但不向量化的标量 | `scalar.cpp` 的 `count_scalar` | 不用 SIMD 能多快，这是公平比较的起点 |
| 允许编译器自动向量化的版本 | `autovec.cpp` 的 `count_autovec` | 编译器免费给了多少 |

手写 intrinsic 要同时和后两行比较：快过 `count_scalar` 说明 SIMD 有用，快过 `count_autovec` 才说明手写有额外价值。`scalar.cpp` 与 `autovec.cpp` 的源码完全相同：

```cpp file=scalar.cpp
std::size_t count_scalar(const std::uint8_t *p, std::size_t n, std::uint8_t value) {
  std::size_t count = 0;
  for (std::size_t i = 0; i < n; ++i) {
    count += p[i] == value;
  }
  return count;
}
```

循环逐字节比较，`p[i] == value` 的 `bool` 结果提升为 0 或 1 后加到 `count`。函数中没有依赖数据的分支，所以运行时间与命中率（等于 `value` 的字节所占比例）无关，0.6 节的测量验证了这一点。

两份相同源码的差别完全来自编译选项。`CMakeLists.txt` 只给 `scalar.cpp` 加上关闭向量化的选项：

```cmake file=CMakeLists.txt
if(CMAKE_CXX_COMPILER_ID STREQUAL "GNU")
  set_source_files_properties(scalar.cpp PROPERTIES
    COMPILE_OPTIONS "-fno-tree-vectorize;-fno-tree-slp-vectorize")
else()
  set_source_files_properties(scalar.cpp PROPERTIES
    COMPILE_OPTIONS "-fno-vectorize;-fno-slp-vectorize")
endif()
```

GCC 的 `-fno-tree-vectorize` 关闭循环向量化，`-fno-tree-slp-vectorize` 关闭 SLP（superword-level parallelism）向量化，即把相邻标量语句合并成向量操作。Clang 的对应选项是 `-fno-vectorize` 与 `-fno-slp-vectorize`。`autovec.cpp` 没有任何附加选项，它在 Release 的 `-O3` 下可以被向量化，但只能用基线 ISA：x86-64 上是 SSE2，AArch64 上是 NEON。

三种基线可能生成相同的机器码，也可能不同。0.5 节会看到，在 x86-64 上 `count_scalar` 每次迭代处理 1 字节，`count_autovec` 每次迭代处理 16 字节。手写 intrinsic 同样不保证与汇编一一对应，编译器仍会折叠常量、合并访存、选择指令和分配寄存器。

## 0.2 AVX-512 实现

AVX-512 版本每次比较 64 个字节，比较结果写进一个 64 位 mask，再用 popcount 数出其中的 1。不足 64 字节的尾部按标量处理，这是全书的默认尾部策略。

```cpp file=avx512.cpp
std::size_t count_avx512(const std::uint8_t *p, std::size_t n, std::uint8_t value) {
  const auto needle = _mm512_set1_epi8(std::bit_cast<char>(value));
  std::size_t count = 0, i = 0;
  for (; n - i >= 64; i += 64) {
    const auto bytes = _mm512_loadu_si512(p + i);
    // mask 的 bit j 为 1 表示 p[i + j] == value，popcount 即本块的匹配数。
    const auto mask = _mm512_cmpeq_epi8_mask(bytes, needle);
    count += std::popcount(static_cast<std::uint64_t>(mask));
  }
  // 源码按标量处理不足 64 字节的尾部。本文件带 -mavx512bw，GCC 可能把这个循环
  // 再自动向量化。第 22 章比较 masked load 等其他尾部方案。
  for (; i < n; ++i) {
    count += p[i] == value;
  }
  return count;
}
```

`_mm512_set1_epi8` 把 `value` 广播到 64 个 lane。它的参数类型是 `char`，`std::bit_cast<char>` 保留 `value` 的全部位，不做数值转换。`_mm512_loadu_si512` 是非对齐读，`u` 表示地址无需 64 字节对齐。`_mm512_cmpeq_epi8_mask` 逐字节比较，结果类型 `__mmask64` 的 bit j 对应第 j 个字节。`std::popcount` 在这个文件中编译为 `popcnt` 指令。

循环条件写作 `n - i >= 64`。循环中始终有 `i <= n`，所以 `n - i` 就是剩余字节数，不会回绕。具体数值：`n = 130` 时主循环执行两次，处理字节 0..127，尾部循环处理字节 128 与 129。

下面看一块之内 mask 的样子。设 `value = ','`，第一块以 `x , y , ` 开头，之后 60 个字节都不是逗号：

| 块内位置 j | 0 | 1 | 2 | 3 | 4..63 |
|---|---|---|---|---|---|
| 字节 | `'x'` | `','` | `'y'` | `','` | 非逗号 |
| mask 的 bit j | 0 | 1 | 0 | 1 | 0 |

书写二进制数时 bit 0 在最右边，所以这块的 mask 写作 `0b1010`（即 `0xA`），popcount 为 2，与块中逗号的个数相同。

这个函数只有在 CPU 支持 AVX-512F 与 AVX-512BW 时才能执行。`CMakeLists.txt` 只给这一个文件加 ISA 选项，并定义宏 `SIMD_HAS_AVX512`，告诉分派器本构建包含该后端：

```cmake file=CMakeLists.txt
if(SIMD_ENABLE_NATIVE AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|AMD64|amd64)$")
  target_sources(ch00 PRIVATE avx512.cpp)
  # 本文件中被实例化的头文件 inline 函数也按 AVX-512 编译，见 README 第 0.2 节。
  set_source_files_properties(avx512.cpp PROPERTIES COMPILE_OPTIONS "-mavx512f;-mavx512bw")
  target_compile_definitions(ch00 PRIVATE SIMD_HAS_AVX512=1)
```

我们没有把 `-mavx512bw` 加到全局编译选项上。全局打开后，编译器可以在任何文件中使用 AVX-512 指令，包括 `count_scalar` 和 `main`，程序在不支持 AVX-512 的机器上可能在分派之前就因非法指令（SIGILL）退出。

按文件隔离仍有两个漏洞，都由 `-mavx512bw` 作用于整个翻译单元造成。第一，编译器可以用 AVX-512 自动向量化文件中的任何循环，包括上面的标量尾部，0.5 节在汇编中看到了这件事。这不影响正确性，因为整个函数只在检测通过后调用。

第二，头文件中的 inline 函数和模板若在这个文件中实例化，也按 AVX-512 编译。C++ 允许每个用到 inline 函数的翻译单元各生成一份它的机器码，编译器把这些副本标为弱符号（weak symbol），链接时只保留其中一份。在本机的 Debug 构建中，`nm` 显示 `avx512.cpp.o` 含有弱符号 `std::popcount<unsigned long>`。设想另一个按基线编译的文件 `other.cpp` 也调用了 `std::popcount`：

```text
avx512.cpp  --(-mavx512f -mavx512bw)-->  avx512.cpp.o: 弱符号 std::popcount<unsigned long>，可能含基线之外的指令
other.cpp   --(基线选项)------------->  other.cpp.o:  弱符号 std::popcount<unsigned long>，只含基线指令
链接：两个同名弱符号只保留一份，保留哪一份由链接器决定，源码无法控制
```

若链接器保留了第一份，`other.cpp` 中的基线代码也会调用它，程序在旧 CPU 上触发 SIGILL，尽管分派器从未选择 `avx512` 后端。函数级 `target` 属性只改变被标注的函数，不改变它调用的 inline 函数，所以其余各章采用它。

## 0.3 NEON 实现

NEON 属于 AArch64 的基线，`neon.cpp` 不需要编译选项。NEON 寄存器宽 128 位，每次处理 16 字节。它的比较结果是一个向量而非 mask 寄存器，计数方式因此不同。

```cpp file=neon.cpp
std::size_t count_neon(const std::uint8_t *p, std::size_t n, std::uint8_t value) {
  const auto needle = vdupq_n_u8(value);
  std::size_t count = 0, i = 0;
  for (; n - i >= 16; i += 16) {
    const auto matched = vceqq_u8(vld1q_u8(p + i), needle);
    // 比较产生 0xff / 0；转成 1 / 0 后求和，上界为 16。
    count += vaddvq_u8(vshrq_n_u8(matched, 7));
  }
  for (; i < n; ++i) {
    count += p[i] == value;
  }
  return count;
}
```

`vdupq_n_u8` 把 `value` 广播到 16 个 lane，`vld1q_u8` 读入 16 个字节，无对齐要求。`vceqq_u8` 在相等的 lane 写 `0xFF`，其余写 `0x00`。`vshrq_n_u8(matched, 7)` 把每个 lane 逻辑右移 7 位，`0xFF` 变为 1，`0x00` 仍为 0。`vaddvq_u8` 把 16 个 lane 横向（horizontal）相加，得到一个 `uint8_t`。和至多为 16，8 位装得下。沿用 0.2 节的例子，一块以 `x , y , ` 开头、其余不是逗号时，前 4 个 lane 的比较结果是 `00 FF 00 FF`，右移后是 `00 01 00 01`，其余 lane 为 0，横向和为 2。

clang 18 为这段代码生成的 AArch64 循环中没有右移指令。它把 `vshrq_n_u8(matched, 7)` 换成了与常量 1 的按位与（`and`），对只含 `0xFF` 与 `0x00` 的输入两者结果相同。编译器知道 `vceqq_u8` 的结果只有这两种值，才能做这个替换。

与 AVX-512 对照，x86 把比较结果放在 mask 寄存器中，每 lane 一位，popcount 直接计数。NEON 把比较结果放在向量中，每 lane 8 位，要先变成 1/0 再横向求和。同一个开头 `x , y , ` 在两种表示下是：

```text
字节位置              0     1     2     3
AVX-512 mask 的位     0     1     0     1      整个 mask 写作 0b...1010，popcount = 2
NEON 比较结果向量    0x00  0xFF  0x00  0xFF    右移 7 位得 00 01 00 01，横向和 = 2
```

前者每个字节对应 1 位，后者每个字节对应 8 位。第 2 章专门讨论这两种表示。

这个实现每块做一次横向求和，并把结果加到通用寄存器中的 `count` 上。另一种做法是用 `vsubq_u8` 把 `0xFF`（即 -1）累减进一个向量累加器，至多 255 块后再横向求和一次。我们在本章不采用它，因为本章的目标是建立测试和测量流程。第 1 章的 `sum_bytes_neon` 演示了这种分批累加，9.3 节分析横向归约与寄存器间搬运放进每块循环时的代价。

本机是 x86，NEON 实现通过交叉编译在 qemu 下运行测试（`make aarch64`）。qemu 只验证正确性，它的运行时间不反映任何 Arm CPU 的性能，本章不给 NEON 性能结论。

## 0.4 分派

分派在运行时为一次调用选择后端。它要回答两个问题：(i) 本构建是否编译了这个后端，(ii) 当前 CPU 能否执行它。`available` 把这两个条件合在一起：

```cpp file=dispatch.cpp
bool available(Backend b) {
  switch (b) {
  case Backend::automatic:
  case Backend::scalar:
  case Backend::autovec:
    return true;
  case Backend::avx512:
#ifdef SIMD_HAS_AVX512
    return cpu::avx512bw();
#else
    return false;
#endif
  case Backend::neon:
#ifdef SIMD_HAS_NEON
    return cpu::neon();
#else
    return false;
#endif
  }
  return false;
}
```

`SIMD_HAS_AVX512` 由 CMake 在编译了 `avx512.cpp` 时定义，回答第一个问题。`cpu::avx512bw()` 调用 GCC/Clang 的 `__builtin_cpu_supports`，它同时检查 CPUID（CPU 报告自身支持哪些扩展的指令）和操作系统是否保存 512 位寄存器状态，回答第二个问题。

只看 CPUID 不够。线程切换时由操作系统保存和恢复寄存器，它通过控制寄存器 XCR0 声明自己会保存哪些寄存器状态。CPU 支持 AVX-512 而 XCR0 中没有开启 AVX-512 状态时，执行 AVX-512 指令会触发非法指令异常，程序收到 SIGILL。

`best_backend` 依次尝试 `avx512`、`neon`，都不可用时返回 `scalar`。`autovec` 只用作比较基线，自动选择不会选它。

`resolve` 把后端名换成函数指针：

```cpp file=dispatch.cpp
CountEqual resolve(Backend b) {
  if (b == Backend::automatic) {
    b = best_backend();
  }
  if (!available(b)) {
    throw std::invalid_argument("当前构建或 CPU 不支持所选后端");
  }
```

强制选择一个不可用的后端时，`resolve` 抛出 `std::invalid_argument`，不会静默回退到标量。静默回退会产生两种错误记录。标为 `avx512` 的基准测的却是标量，标为 `avx512` 的测试验证的也是标量。在本机上，`simd_demo` 打印"后端：avx512，逗号计数：2"，`simd_demo neon` 打印"当前构建或 CPU 不支持所选后端"并以状态 1 退出。

`count_equal` 每次调用都执行一次 `resolve`。这对偶尔调用的场合足够方便。热循环应当先调用一次 `resolve` 取得函数指针，再反复调用该指针，把检测开销移出循环。0.6 节测量了两者的差别。

## 0.5 编译、读汇编与向量化报告

编译器的输出是判断"代码做了什么"的直接证据。`make asm` 运行 `tools/assembly.py`，它从 `compile_commands.json` 中取出每个文件的编译命令，原样加上 `-S` 生成汇编，所以 `avx512.cpp` 的汇编带着它自己的 `-mavx512f -mavx512bw`。输出位于 `build/release/assembly/`，文件名形如 `00_environment_avx512.cpp.s`。

读汇编时不要从函数入口逐行猜。我们按四步读：(i) 找循环回边（back edge），即跳回前面标签的条件跳转，(ii) 看循环中指针或下标每次增加多少，得出每次迭代读多少字节，(iii) 找循环中对栈（`(%rsp)` 或 `(%rbp)`）的读写，它们通常是 spill，即寄存器不够用时把值临时存到栈上再读回，(iv) 看循环里是否反复 load 同一个常量。下面两段是本机 GCC 14.2 `-O3` 的输出节选，只保留循环体。GCC 默认输出 AT&T 语法：源操作数在前，目的操作数在后，`(%rdi)` 表示地址 `%rdi` 处的内存，`$1` 表示立即数 1。

`count_scalar` 的循环（标签 `.L3`）：

```text
.L3:
	xorl	%ecx, %ecx
	cmpb	%dl, (%rdi)
	sete	%cl
	addq	$1, %rdi
	addq	%rcx, %rax
	cmpq	%rdi, %rsi
	jne	.L3
```

逐行读：`xorl` 把 `%ecx` 清零，`cmpb` 比较内存字节 `p[i]` 与 `%dl` 中的 `value`，`sete` 在相等时把 `%cl` 置 1（对应源码中 `bool` 到整数的提升），`addq %rcx, %rax` 把 0 或 1 加到 `count`，最后两行比较指针与末尾地址 `%rsi` 并跳回。回边是 `jne .L3`，指针 `%rdi` 每次加 1，所以每次迭代读 1 字节，执行 7 条指令。循环中没有栈访问，也没有分支依赖数据。

`count_avx512` 的主循环（标签 `.L5`）：

```text
.L5:
	vpcmpb	$0, (%rcx), %zmm6, %k0
	addq	$64, %rcx
	kmovq	%k0, %rsi
	popcntq	%rsi, %rsi
	addq	%rsi, %rax
	cmpq	%rcx, %r9
	jne	.L5
```

指针每次加 64，同样是 7 条指令。`vpcmpb` 的立即数 `$0` 选择相等比较，结果写入 mask 寄存器 `k0`。源码中的 `_mm512_loadu_si512` 没有单独出现：GCC 把读内存折叠进了 `vpcmpb` 的内存操作数。广播值 `%zmm6` 在循环外准备好，循环内不再 load。`kmovq` 把 mask 从 `k0` 搬到通用寄存器，`popcntq` 计数。

`count_autovec` 的循环每次让指针加 16，共 35 条指令。其中 `pcmpeqb` 做比较，`pand` 把比较结果变成 0/1，其余大多是 `punpck*` 与 `paddq`：源码的累加器是 64 位的 `size_t`，GCC 忠实保留了这个类型，把每个字节的 0/1 逐级拓宽到 64 位再累加。手写版本把 64 个比较结果压成一个 mask 再 popcount，避开了这些拓宽。这个差别要从汇编中读出，看源码看不出来。

AVX-512 文件中还有一处源码里没有的向量代码。尾部循环之后出现了 `vpcmpb` 加 `vpmovzx*` 的 64 字节循环与一段 `ymm` 寄存器的 32 字节代码，这是 GCC 用 AVX-512 和 AVX2 自动向量化了标量尾部。0.2 节说的第一个漏洞就是它。

编译器也能直接报告它向量化了哪些循环。打开 `SIMD_VECTOR_REPORT` 后，GCC 收到 `-fopt-info-vec-optimized -fopt-info-vec-missed`，Clang 收到 `-Rpass=loop-vectorize -Rpass-missed=loop-vectorize`：

```sh
cmake --preset release -DSIMD_VECTOR_REPORT=ON
cmake --build --preset release --target ch00 2>&1 | grep 00_environment
cmake --preset release -DSIMD_VECTOR_REPORT=OFF   # 看完后关闭
```

本机 GCC 14.2 对本章文件报告了四行：`autovec.cpp:7` 的循环"loop vectorized using 16 byte vectors"，`avx512.cpp:16` 的尾部循环分别用 64 字节和 32 字节向量化，`avx512.cpp:8` 的主循环"couldn't vectorize loop"。最后一条在意料之中，因为那个循环已经由 intrinsic 写成向量代码。`scalar.cpp` 没有任何报告，因为向量化器在这个文件中整体关闭。

## 0.6 基准为什么会骗人

基准测的是计时区域中执行的指令，它们不一定等于源码描述的工作。优化器有三种常见方式让工作消失：(i) 死代码消除（dead code elimination），结果从未被使用时整个计算可以删除，(ii) 常量传播（constant propagation），输入在编译期已知时结果可以在编译期算出，(iii) 循环不变量外提（loop-invariant code motion），每次迭代输入相同而函数无副作用时，可以只算一次，再把结果重复使用。

我们用三层措施防止这些优化。第一层是运行时生成数据：输入由固定种子 `0x51ad`（十进制 20909）的 `std::mt19937` 在计时前生成，编译器无法在编译期知道它。第二层是编译隔离：被测函数位于独立的翻译单元，顶层 `CMakeLists.txt` 关闭了链接时优化（LTO），基准循环还通过 `resolve` 返回的函数指针调用，编译器看不到函数体，只能假定每次调用都有副作用。

第三层是 Google Benchmark 的屏障，即下面计时循环中的 `DoNotOptimize` 与 `ClobberMemory`：

```cpp file=bench.cpp
  for (auto _ : state) {
    (void)_;
    const auto *p = data.data() + chunk * stride + offset;
    // 让编译器认为 p 每次都可能不同，调用不能被当作循环不变量提出循环。
    benchmark::DoNotOptimize(p);
    auto result = with_dispatch ? simd::count_equal(p, n, 0, backend) : fn(p, n, 0);
    // 结果被视为已使用，调用不能被当作死代码删除。
    benchmark::DoNotOptimize(result);
    benchmark::ClobberMemory();
    if (++chunk == chunks) {
      chunk = 0;
    }
  }
```

循环每次迭代从 `chunks` 个块中取下一块的起点 `p`：`stride = n + 64` 是相邻块的间距，`offset` 是起点相对缓冲区的偏移，`fn` 是计时前 `resolve` 得到的函数指针，`with_dispatch` 为真时改为每次调用 `count_equal`。

`DoNotOptimize(x)` 是一段空的内联汇编，它向编译器声明会读取并可能修改 `x`。编译器因此必须在这一点算出 `x` 的值，并且之后不能再假定 `x` 不变。`ClobberMemory()` 是一段带 `"memory"` clobber 的空内联汇编，编译器必须假定所有内存都可能被读写，不能把数组内容缓存在寄存器中跨过它。两者本身不生成指令，只约束优化器。

这些屏障有局限。它们只约束使用点，不阻止编译器在被测函数内部做任何优化，例如 0.5 节的尾部向量化。它们会强迫值落到寄存器或内存，偶尔会给计时循环加上额外的读写。它们也不能证明工作确实发生了。把变量声明为 `volatile` 同样不能证明这一点，而且每次访问都会变成一次内存读写。最直接的确认方法是读计时循环的汇编，看到 `call` 或内联后的循环体。

计时范围要写清楚。初始化、分配和正确性检查都在 `for (auto _ : state)` 之外。`count/<backend>` 在计时前调用一次 `resolve`，计时区域包含一次间接调用和 kernel（被测的计数函数本身）。`count/dispatch` 在每次迭代调用 `simd::count_equal`，计时区域另含一次 `resolve`。每条结果的标签写出了种子和计时范围，例如"seed=20909; 计时含函数调用与每次调用的 resolve"。

报告单位随输入长度而变。短输入的时间主要花在调用、分派、分支和尾部上，除以很小的字节数会得到不稳定的 GB/s，所以短输入报 ns/调用。长输入的时间由逐字节工作主导，报吞吐量（throughput），即 GB/s 或 cycles/byte，才有比较意义。

工作集（working set）决定数据来自哪一级缓存。`chunks = 1` 时每次迭代读同一个缓冲，`n = 4096` 留在 L1d，`n = 1 MiB` 留在 L2。`chunks = 256` 时基准轮流读 256 个相距 `n + 64` 字节的块，总工作集约 256 MiB，大于本机每路 45 MiB 的 LLC，数据主要来自内存。换一台机器要按它的缓存大小调整 `chunks`。

`bench.cpp` 为每个可用后端注册 7 个配置：`n` 取 16、64、4096、1 MiB（命中率 50%，即参数 `density:50`，偏移 0），再加 `n = 4096` 时命中率 0 和偏移 1 两个对照，以及 1 MiB 乘 256 块的大工作集。`count/dispatch` 只测 16、64、4096 三个长度，因为长输入上分派开销被 kernel 时间淹没。本机共 24 个配置，`make bench CH=00` 依次运行它们。

下表是一次测量的中位数，单位 ns/调用。环境：Intel Xeon Gold 5418Y，GCC 14.2，Google Benchmark 1.7.0，`taskset -c 10` 固定核心，10 次重复并随机交错（`--benchmark_repetitions=10 --benchmark_enable_random_interleaving=true`）。机器开启了频率调节，测量时可能有其他用户的负载。

| 配置 | scalar | autovec | avx512 | dispatch |
|---|---|---|---|---|
| `n=16` | 11.1 | 4.88 | 10.9 | 11.1 |
| `n=64` | 26.0 | 15.6 | 3.22 | 3.58 |
| `n=4096` | 1510 | 787 | 39.0 | 38.7 |
| `n=1 MiB, chunks=1` | 383 199 | 200 341 | 17 251 | |
| `n=1 MiB, chunks=256` | 389 427 | 223 105 | 77 570 | |

表中可以读出四个趋势：

1. `n = 16` 时 `avx512` 与 `scalar` 一样慢，因为不足 64 字节的输入全部走标量尾部，`autovec` 反而快 2.3 倍，它的 16 字节循环恰好执行一次。同一个 `avx512` 处理 64 字节只要 3.22 ns，比 16 字节快。
2. `n = 4096` 时 `avx512` 比 `scalar` 快约 39 倍，比 `autovec` 快约 20 倍。
3. 工作集超过 LLC 后，`avx512` 从 `n = 4096`（L1d）时的约 105 GB/s 降到约 13.5 GB/s。同样的工作集只让 `scalar` 比 `chunks = 1` 时慢约 1.6%，它每字节执行 7 条指令，约 2.7 GB/s 的速度还碰不到内存带宽。`n = 1 MiB, chunks = 1` 这一格 10 次重复的变异系数（coefficient of variation，标准差除以均值）达 28%，波动大到无法与其他格可靠比较，我们不从它得出结论。
4. `dispatch` 在 `n = 64` 时比直接调用多约 0.36 ns，`n = 4096` 时差别在噪声以内。

表中没有列出两个对照配置。`n = 4096` 时命中率 0 与 50% 的结果相差不到 0.5%，偏移 1 与偏移 0 相差不到 1.2%，与 0.1 节"没有依赖数据的分支"一致。

## 0.7 实验记录卡

一次测量只有在别人能复现、能反驳时才算证据。每个性能实验填写一张记录卡，至少包含下面的字段。第一次实验每次只改变一个变量，提升小于样本噪声时写"不足以区分"。

```text
章节 / 实验编号：
假设：               （例如："n=4096 时 avx512 比 autovec 快 10 倍以上"）
CPU / OS：           （lscpu 的型号、核心、频率策略，是否虚拟机）
编译器 / flags：     （版本，Release 选项，本文件的 ISA 选项）
源码版本：           （git rev-parse HEAD，是否有未提交改动）
后端状态：           编译通过 / 实机正确性 / 实机性能，三项分别填写
输入：               长度、分布（命中率）、种子、偏移、工作集（chunks）
语义与输出量：       （契约，本次输出了什么，例如一个计数）
计时范围：           （是否含分派、分配、初始化、函数调用）
原始数据：           （results/<时间戳>/samples.json，热循环汇编文件）
统计：               样本数、中位数、P10、P90
证据：               （汇编中的循环、计数器、对照配置）
替代解释：           （频率、其他负载、缓存状态、对齐……）
下次只改变的变量：
```

"后端状态"分三项填写，因为三者可以不同。本章的 NEON 后端在本机的状态是：编译通过，qemu 下正确性通过，实机正确性与实机性能未验证。

`tools/record_bench.py` 自动保存记录卡需要的大部分原始数据。它在 `results/<UTC 时间戳>/` 下写入 (i) `samples.json`，即 Google Benchmark 的原始 JSON，包含每次重复的样本，(ii) `environment.json`，包含 UTC 时间、OS、`lscpu` 输出、编译器版本、`git rev-parse HEAD`、`git status --short`、完整命令行、种子和计时范围说明，(iii) 构建目录中的 `compile_commands.json` 与 `CMakeCache.txt`，记录每个文件的完整编译选项。

脚本默认读取 `build/release`，过滤器为 `count/.*/n:4096/density:50/offset:0/chunks:1$`，即三个后端与 `count/dispatch` 在 4096 字节上的对照，10 次重复，随机交错。它不保存汇编，也不计算 P10 和 P90，这两项要从 `make asm` 的输出和 JSON 样本中自己补上。

## 测试

`test.cpp` 把每个后端与 `std::count` 对照，即差分测试。参数化测试对 `auto`、`scalar`、`autovec`、`avx512`、`neon` 各运行一次，当前平台没有的后端记为 skipped。`LengthsOffsetsAndDistributions` 覆盖三个维度：(i) 长度 0..129 全部取到，跨过 16 字节和 64 字节块边界前后，再加 255、256、257、4096、65537，(ii) 偏移 0..63，覆盖相对 cache line 的所有起点，(iii) 全 0、全 255、随机三种分布，各配 0、127、128、255 四个 needle。

127 与 128 位于有符号字节的边界，能发现把 `value` 误当作有符号 `char` 再与提升后的字节比较这类转换错误。`AllByteValuesAndExactSizeObjects` 对长度 1..129 遍历全部 256 个字节值，检查全匹配与全不匹配。

越界读不一定产生错误结果，所以单靠比较结果发现不了。我们用两种互补的工具检查读取范围。AddressSanitizer（`make sanitize`）检查对象边界：`AllByteValuesAndExactSizeObjects` 的输入是恰好 `n` 字节的 `std::vector`，读到第 `n` 个字节会报告 heap-buffer-overflow，即使那个地址在同一页内可读。保护页检查越过页边界的访问，它不依赖插桩，在 Release 构建中照样有效：

```cpp file=guard_page_test.cpp
    auto fn = simd::resolve(b);
    // n=0 时传入的指针指向不可访问页，空输入连一个字节也不能读。
    for (std::size_t n = 0; n <= 129; ++n) {
      std::memset(guard.tail(n), 0, n);
      EXPECT_EQ(fn(guard.tail(n), n, 0), n) << simd::name(b) << " n=" << n;
    }
```

`simd::test::GuardedBuffer` 映射两页内存，把第二页设为不可访问。`guard.tail(n)` 返回第一页最后 `n` 个字节的起点，所以 `p[n - 1]` 是可读页的最后一个字节，`p[n]` 落在不可访问页上。实现只要多读一个字节，进程就收到 SIGSEGV。`n = 0` 时 `p` 本身指向不可访问页，这检查了"空输入不读任何字节"。

例如 `n = 100` 时，`avx512` 的主循环读字节 0..63，若有人把尾部改成再读一整块 64 字节，这次读会覆盖字节 64..127，越过页尾 28 字节，测试立即崩溃。这个测试只检查末端，读 `p` 之前的字节仍落在可读页内，它发现不了。

测试的规模按耗时控制。本机 Release 构建约 0.5 秒，ASan/UBSan 的 Debug 构建约 5.6 秒，qemu 下约 9.7 秒。

```sh
./build/release/labs/00_environment/ch00_test --gtest_filter='*Ch00*'
make sanitize     # Debug + ASan/UBSan
make aarch64      # zig 交叉编译，在 qemu-aarch64 下运行，只验证正确性
```

失败时按症状缩小范围：

- 只在某些字节值失败：先查有符号与无符号解释。
- 每 16 或 64 字节出错一次：先查块边界。
- 只在特定长度失败：先查尾部。
- 结果偶尔不同：先查未初始化数据和越界读。
- 结果正确但更慢：先确认执行的是哪个后端、计时包含什么，再看汇编。

## 练习

#### 练习 0A `test_matrix`（实践）

修改 `test.cpp` 中的 `lengths` 与分布。先把长度改为只取 0、1、15、16、17、63、64、65、4096，运行测试并记录耗时。再加入一种"每隔 k 个字节放一个 needle"的分布，取 k = 1、7、64。最后把 `count_avx512` 尾部循环的条件故意改成 `i + 1 < n`，让它漏掉最后一个字节。记录哪些长度失败、哪些长度通过，用块宽 64 解释这个规律，然后恢复原样。

#### 练习 0B `asm_diff`（实践）

运行 `make asm`，比较 `00_environment_scalar.cpp.s` 与 `00_environment_autovec.cpp.s`。对每个文件写出：循环回边所在的标签，每次迭代读多少字节，循环体有几条指令，循环中有没有 spill。然后把 `autovec.cpp` 中 `count` 的类型改为 `std::uint32_t`，重新生成汇编，数一数循环体中 `punpck*` 指令的数量如何变化，并解释原因。再说明这个改动为什么违反契约（提示：考虑 `n >= 2^32`）。不要预设哪个版本更快，用 `ch00_bench --benchmark_filter=autovec` 测量后再下结论。

#### 练习 0C `dead_code`（推荐）

在 `bench.cpp` 的计时循环中去掉 `benchmark::DoNotOptimize(result)`，把调用改成丢弃返回值的语句，重新构建并运行 `--benchmark_filter=scalar/n:4096`，同时用 `objdump -d --no-show-raw-insn` 查看 `ch00_bench` 中计时循环是否还有 `call`。然后在 `bench.cpp` 中写一个与 `count_scalar` 相同的 `static` 函数并直接调用它，同样丢弃返回值，再测一次。记录两次的时间，并用汇编解释差别。

提示：在本机 GCC 14.2 上，第一次的时间不变，因为函数体在另一个翻译单元中，编译器必须保留调用。第二次函数体可见、结果无人使用，计数循环被整个删除，每次迭代只剩约 1 ns 的循环开销，换算出的吞吐量超过 3 TB/s。这说明本章的计时结果同时依赖编译隔离和屏障，去掉其中一层不一定立刻暴露问题。

#### 练习 Q0.1 `checksum`（思考）

一个基准每次迭代把返回值累加进 `sum`，计时结束后打印 `sum`。说明为什么这样仍可能没有测到 kernel 的工作。

提示：若函数体对编译器可见且无副作用，而每次迭代的输入都相同，编译器可以只调用一次，再把结果乘以迭代次数，或把计算提出循环。输入也可能在编译期已知而被常量传播。校验和只证明结果被使用，不证明每次迭代都计算了它。要检查计时循环的汇编中是否每次都有调用或循环体。本机用 GCC 14.2 把可见的标量函数写进 Google Benchmark 循环试验时，编译器没有做这种外提，每次迭代仍执行计数循环。这只是一个编译器在一段代码上的选择，不能当作保证。

#### 练习 Q0.2 `units`（思考）

说明为什么 32 字节的输入应当报告 ns/调用，而不只报告 GB/s。用上表中 `avx512` 在 `n = 16` 与 `n = 64` 两行的数字算出各自的 GB/s，解释为什么吞吐量随长度的变化会误导读者。

提示：短调用的成本主要来自调用、分派、分支和尾部，不与字节数成正比。按上表计算，`avx512` 在 16 字节上约 1.5 GB/s，在 64 字节上约 20 GB/s，原因是 16 字节全部走标量尾部，这不是"吞吐量"能描述的。ns/调用直接反映一次请求的成本。长输入再报 GB/s 或 cycles/byte。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 广播字节常量 | `_mm512_set1_epi8` | `vdupq_n_u8` |
| 非对齐读 | `_mm512_loadu_si512` | `vld1q_u8` |
| 逐字节相等比较 | `_mm512_cmpeq_epi8_mask`（结果为 `__mmask64`） | `vceqq_u8`（结果为 `0xFF`/`0x00` 向量） |
| 比较结果变为 1/0 | 不需要，mask 每 lane 一位 | `vshrq_n_u8(x, 7)` |
| 计数 | `std::popcount`（`popcnt`）作用于 mask | `vaddvq_u8` 横向求和 |

两列的差别集中在后两行：mask 寄存器中的位可以直接计数，NEON 的向量结果要先转换再横向求和。

## 延伸阅读

- [Google Benchmark User Guide](https://github.com/google/benchmark/blob/main/docs/user_guide.md)：读 Preventing Optimization（`DoNotOptimize` 与 `ClobberMemory`）、Statistics Reporting 与 Random Interleaving 三节。
- [GCC x86 Built-in Functions](https://gcc.gnu.org/onlinedocs/gcc/x86-Built-in-Functions.html)：`__builtin_cpu_supports` 支持的特性名与语义。
- [GCC Developer Options](https://gcc.gnu.org/onlinedocs/gcc/Developer-Options.html)：`-fopt-info` 的写法与过滤选项。Clang 的对应文档是 [Auto-Vectorization in LLVM](https://llvm.org/docs/Vectorizers.html) 中的诊断一节。
- [AddressSanitizer](https://github.com/google/sanitizers/wiki/AddressSanitizer)：ASan 能发现与不能发现的错误类别。
- [Intel 64 and IA-32 Architectures Software Developer Manuals](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)：该页同时列出 Optimization Reference Manual。按自己的处理器查前端、访存与 AVX-512 相关章节，不必线性阅读。
- [llvm-mca](https://llvm.org/docs/CommandGuide/llvm-mca.html)：先读 DESCRIPTION 与 timeline 两节，知道它能回答"一段循环的稳态时间线"即可。
- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html) 与 [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：按名字查本章 intrinsic 的语义与对应指令。
