# 第 10 章 · 内存、向量宽度与测量设计

前面各章的 kernel 都在几 KB 的输入上验证和测量，数据留在最快的缓存里。同一个 kernel 放进真实程序后，输入可能来自内存，调用可能只处理十几个字节，扫描本身也可能只占总时间的一小部分。这三种情形回答三个不同的问题：kernel 吞吐量、短调用延迟和应用收益。本章说明怎样分别测量它们，以及怎样从测量结果推出"慢在哪里"。

本章的代码以基准（benchmark）为主。两个很小的 kernel 用来对照流量：只读的 `sum_u64` 和读写的 `copy`。基准让它们在 L1、L2、LLC 与内存四种工作集下运行，再测量第 2 章的早退搜索和第 0 章的短调用。正文给出本机的测量表，并用一个每块成本模型和 Amdahl 约束解释表中的数字。

本章的主线是四个问题：(i) 数据来自哪一级存储（10.1 节），(ii) 处理 n 个输入字节产生多少内存流量（10.2 节），(iii) 稳态循环每块要花多少周期（10.3 节），(iv) kernel 的提速能让整个程序快多少（10.4 节）。10.5、10.6 节的基准设计与测量表按这四个问题解读，10.7、10.8 节整理正确性测试的覆盖维度和性能判断中常见的错误预测。

先修：第 0 章（基准与实验记录卡）、第 2 章（`find_first_of`）。第 8、9 章分析依赖链与执行资源，本章的成本模型直接使用这两类下界。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | `sum_u64` 与 `copy` 的契约、`*_impls()` 列表、`amdahl`、`make_cycle` 与练习声明 |
| `scalar.cpp` | 标量参考、`copy_memcpy` 基线与 `make_cycle` |
| `x86.cpp` | AVX-512F 实现，包括 non-temporal store 版本 `copy_avx512_stream` |
| `neon.cpp` | NEON 实现 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 差分测试、哨兵测试、保护页测试与 `amdahl` 的数值 |
| `bench.cpp` | 工作集扫描、早退搜索、短调用与指针追逐四组基准 |

```sh
cmake --build --preset release && ./build/release/labs/10_memory/ch10_test
taskset -c 30 ./build/release/labs/10_memory/ch10_bench --benchmark_repetitions=10 \
  --benchmark_enable_random_interleaving=true --benchmark_report_aggregates_only=true
```

运行全部基准约 5 分钟，最大的配置同时占用约 1 GiB 内存（512 MiB 的输入加同样大的输出）。

## 10.1 数据来自哪里

一次 load 的耗时取决于数据所在的层级。重复处理同一个小数组时，第一遍之后的读取几乎都来自 L1。轮换一个大于 LLC 的数据集，每次读取都要从内存取回，这才接近流式（streaming）处理的内存压力。两种测法回答不同的问题，报告时要写明用的是哪一种。

本机的缓存层次可以用 `lscpu -C` 查询，也可以逐级读 `/sys/devices/system/cpu/cpu0/cache/index*/` 下的 `level`、`type`、`size`、`ways_of_associativity` 与 `shared_cpu_list`。下表是本机 Intel Xeon Gold 5418Y（Sapphire Rapids，2 路，每路 24 核）的查询结果，换一台机器数值会不同。

| 层级 | 容量 | 相联度 | 共享范围 |
|---|---|---|---|
| L1d | 48 KiB | 12 路 | 每核（同核两个超线程共享） |
| L2 | 2 MiB | 16 路 | 每核 |
| L3（LLC） | 45 MiB | 15 路 | 每路 24 核共享 |

cache line 为 64 字节，页大小为 4 KiB。本机的透明大页（transparent huge pages）设置为 `always`。在一个分配两块 512 MiB `std::vector` 并反复扫描的测试程序中，`/proc/<pid>/smaps_rollup` 显示约 1 GiB 的常驻内存几乎全部由 2 MiB 大页承载。表中的容量决定了本章基准的工作集档位：16 KiB 在 L1d 内，256 KiB 在 L2 内，4 MiB 在 LLC 内，64 MiB 与 512 MiB 超过 LLC。

访问模式决定了受哪种量限制。连续扫描的地址可以预测，硬件预取会提前发出许多请求，多次 miss 的等待互相重叠，这时受带宽（bandwidth）限制。指针追逐（pointer chasing）的下一个地址要等这次 load 返回才知道，miss 无法重叠，每步都付一次完整的延迟（latency）。练习 `pointer_chase` 在本机测得每步延迟：L1 内 1.79 ns，L2 内 5.72 ns，LLC 内 30.7 ns，512 MiB 工作集 111 ns。

在 512 MiB 工作集上比较两种访问。指针追逐每 111 ns 取回一条 64 字节的 line，折合 64 / 111 ns ≈ 0.58 GB/s。连续扫描的 `sum_u64_avx512` 在同一工作集上测得 18.47 GB/s（10.6 节），约为前者的 32 倍。两者读的是同一种内存，每条 line 的延迟相同，差别在于同时有多少个请求在途（in flight），即已经发出、尚未返回。

Little 定律把这三个量联系起来：带宽 = 同时在途的字节数 / 延迟。18.47 GB/s 乘以 111 ns 约为 2050 字节，即单核平均约有 32 条 cache line 同时在途，而指针追逐每次只有 1 条，这就是上面 32 倍的来源。单核能维持的在途 miss 数有上限，所以单核的流式带宽低于内存控制器的总带宽。

另有三个与地址有关的成本。(i) 跨 cache line：起点不是 64 的倍数时，一次 64 字节的 load 要读两条 cache line。(ii) 跨页：跨越 4 KiB 边界的访问需要两次地址转换，TLB miss 时还要遍历页表。(iii) store 转发（store forwarding）：刚写过的数据立即以不同的宽度或偏移读回时，转发可能失败，load 要等 store 写入缓存。10.6 节测量第一项。2 MiB 大页让 512 MiB 只需 256 个页表项，我们据此推断本机的大工作集结果基本不含第二项，但没有用计数器核实。

## 10.2 只读与读写：两个流量对照 kernel

只读扫描每个输入字节从内存读一次。复制还要写出同样多的字节，而写出的流量比"输出字节数"更大。本节用两个最简单的 kernel 让这个差别可以测量。

`sum_u64` 的契约如下。它对每个元素只读一次，不写内存，返回值让编译器无法删掉读取。

```cpp file=kernels.hpp
// 返回 in 中全部元素之和，按模 2^64 回绕。每个元素只读一次，不写内存。
using SumFn = std::uint64_t(std::span<const std::uint64_t> in);
```

例如 `{1, 2, 3}` 的结果是 6，`{2^64 - 1, 2}` 回绕为 1。AVX-512 版本用四个累加器，每轮读 4 块共 256 字节：

```cpp file=x86.cpp
  __m512i a0 = _mm512_setzero_si512();
  __m512i a1 = a0;
  __m512i a2 = a0;
  __m512i a3 = a0;
  std::size_t i = 0;
  for (; n - i >= 32; i += 32) {
    a0 = _mm512_add_epi64(a0, _mm512_loadu_si512(p + i));
    a1 = _mm512_add_epi64(a1, _mm512_loadu_si512(p + i + 8));
    a2 = _mm512_add_epi64(a2, _mm512_loadu_si512(p + i + 16));
    a3 = _mm512_add_epi64(a3, _mm512_loadu_si512(p + i + 24));
  }
```

每个 `_mm512_add_epi64` 只依赖自己的累加器，四条加法链互不等待。10.3 节说明为什么要不止一条：一条链每周期只能前进一块，而本机每周期可以读两块，四条链留有余量。循环之后的单块循环处理剩余的整块，标量处理不足 8 个元素的尾部。

最后的横向归约不用 `_mm512_reduce_add_epi64`。GCC 14 的头文件把它实现为 `long long` 向量的加法，有符号溢出是未定义行为，ASan/UBSan 构建在随机输入上报告了这个溢出。代码因此把 8 个 lane 存进 `uint64_t` 数组再相加，无符号加法按模 2^64 回绕，正好是契约要求的语义。NEON 版本结构相同，四个 `uint64x2_t` 累加器每轮读 64 字节，`vaddvq_u64` 本身就是无符号归约。

`copy` 的契约要求不写输出范围以外的字节：

```cpp file=kernels.hpp
// 把 in 复制到 out 的前 in.size() 个字节，不写 out 的其余字节。
// 要求 out.size() >= in.size()，in 与 out 不重叠。
using CopyFn = void(Bytes in, MutableBytes out);
// 基线：调用 std::memcpy。glibc 在运行时按长度和 CPU 选择实现，它本身已经向量化。
void copy_memcpy(Bytes in, MutableBytes out);
```

基线直接调用 `std::memcpy`，我们把它命名为 `copy_memcpy`，因为它并非标量代码。AVX-512 版本每次读 64 字节、写 64 字节，尾部交给 `copy_memcpy`：

```cpp file=x86.cpp
  for (; n - i >= 64; i += 64) {
    _mm512_storeu_si512(out.data() + i, _mm512_loadu_si512(in.data() + i));
  }
  copy_memcpy(in.subspan(i), out.subspan(i));
```

NEON 版本用 `vld1q_u8` 与 `vst1q_u8` 每次搬 16 字节。

### 写分配

普通 store 写入一条不在缓存中的 cache line 时，核心先发出读所有权请求（read for ownership，RFO），把整条 line 读进缓存，再在其中修改。这个策略叫写分配（write-allocate）。被修改的 line 以后被挤出缓存时还要写回内存。所以复制 n 字节、工作集大于 LLC 时，内存流量是读输入 n、RFO 读输出 n、写回输出 n，共 3n，比"输入 + 输出"的 2n 多一半。

RFO 这一份读流量可以用 `perf stat` 核对。`l2_lines_in.all` 事件统计填入 L2 的 cache line 数，本机允许普通用户统计自己进程的这类核心事件。复制或扫描 512 MiB（8388608 条 line）并扣除准备阶段后，`sum_u64_avx512` 每读一条 line 填入 1.00 条，`copy_avx512` 每复制一条 line 填入 2.00 条，多出的那一条是 RFO 读回的输出 line。写回的 n 要用内存控制器上的 uncore 计数器测量，本机普通用户无权访问，所以这一份是推断，没有直接测量。

### non-temporal store

non-temporal store 绕过写分配。名字中的 temporal 指时间局部性（temporal locality），即刚访问过的数据很快会再被访问。non-temporal store 告诉 CPU 这些数据短期内不会再读，不必为它们分配缓存。数据先进入写合并缓冲区（write-combining buffer），凑满整条 line 后直接写往内存，不读旧内容，也不占用缓存。复制的流量因此降为 2n。

```cpp file=x86.cpp
  // _mm512_stream_si512 要求目的地址 64 字节对齐，否则触发 #GP。先用普通 store 写到对齐处。
  const auto misalign = static_cast<std::size_t>(reinterpret_cast<std::uintptr_t>(dst) % 64);
  const std::size_t head = std::min(n, (64 - misalign) % 64);
  copy_memcpy(in.first(head), out.first(head));
  std::size_t i = head;
  for (; n - i >= 64; i += 64) {
    _mm512_stream_si512(reinterpret_cast<__m512i *>(dst + i), _mm512_loadu_si512(in.data() + i));
  }
  copy_memcpy(in.subspan(i), out.subspan(i));
  // non-temporal store 是弱序的。sfence 保证调用者之后的 store 不会先于它们被其他核看到。
  _mm_sfence();
```

`_mm512_stream_si512`（`vmovntdq`）要求目的地址 64 字节对齐，地址不对齐时 CPU 触发一般保护异常。代码先算出 `dst` 距下一个 64 字节边界的字节数 `head`，用普通 store 写完这段，再开始流式写。例如 `dst` 的地址模 64 余 16 时，`head = 48`，主循环从第 48 字节开始。输入只用非对齐 load，不需要对齐。测试 `Ch10.CopyOutputOffsets` 遍历输出偏移 0..63 检查这段头部。

non-temporal store 不遵守普通 store 之间的顺序。若另一个线程通过一个标志位得知数据已写好，写标志之前必须执行 `sfence`，否则对方可能先看到标志、后看到数据。我们把 `_mm_sfence()` 放在函数末尾，调用者不必知道内部用了哪种 store。

它适用于输出很大、短期内不会再读的场合。输出若马上被读，或整个工作集装得进缓存，绕过缓存反而让下一次读取 miss，10.6 节的 16 KiB 一行显示了这个代价。glibc 的 memcpy 已经按长度做了这个选择。本机 glibc 2.41 的 `x86_non_temporal_threshold` 为 `0x1780000`（23.5 MiB，用 `ld.so --list-tunables` 查看），超过它的复制改用 non-temporal store。用 `GLIBC_TUNABLES=glibc.cpu.x86_non_temporal_threshold=0xffffffffffff` 把阈值调到极大后，`copy_memcpy` 在 512 MiB 上从约 13 GB/s 降到约 7.8 GB/s，与普通 store 的 `copy_avx512` 相当。

### 流量口径

估算带宽上限时要写出计算口径，即"每秒处理多少字节"中的字节指哪些字节。下表按本节的分析列出几类 kernel 处理 n 个输入字节时的内存流量，工作集大于 LLC。

| kernel | 读输入 | RFO 读输出 | 写回输出 | 内存流量 |
|---|---|---|---|---|
| 只读扫描（`sum_u64`） | n | 0 | 0 | n |
| 复制，普通 store（`copy_avx512`） | n | n | n | 3n |
| 复制，non-temporal store（`copy_avx512_stream`） | n | 0 | n | 2n |
| 过滤，输出 k 字节，普通 store | n | k | k | n + 2k |

内存带宽固定时，按输入字节计的吞吐量上限与最后一列成反比。所以不能把 memcpy 的速度当作所有算法的上限：只读扫描的流量是 n，输出很少（k 远小于 n）的过滤接近 n，它们每秒都可以比 memcpy 处理更多的输入字节。

本章基准的 `bytes_per_second` 按输入字节计，`rw_per_second` 按输入加输出计，即前者的 2 倍。对复制而言两者都不是内存流量，内存流量要按上表从输入字节数推算。

## 10.3 每块成本模型

一个稳态循环每处理一块要花多少周期，可以先从四个下界估计：(i) 依赖下界，循环携带依赖链上的延迟，(ii) 执行资源下界，最忙的执行端口每块要执行的 μop 数，(iii) 前端下界，每块的 μop 数除以每周期能发射的 μop 数，(iv) 访存下界，每块的 load、store 与缓存或内存带宽。乱序执行让这四种等待互相重叠，所以四者取最大值，不能相加：

```text
cycles/block ≈ max(依赖下界, 执行资源下界, 前端下界, 访存下界)
```

这个式子只给出估计。它忽略了调用开销、分支预测失败和频率变化，用来判断哪一项起支配作用，再用测量核对。

单位换算要分两步。设块大小 B = 64 字节，测得 4 cycles/block，则为 4 / 64 = 0.0625 cycles/byte。周期数与频率无关。只有知道循环运行时的有效频率 f，才能换算为 f / 0.0625 bytes/s。

本机的 `sum_u64_scalar` 正好是这个例子。GCC 14.2 在 `-O3` 下把它自动向量化为 SSE2：每次迭代一条 `movdqu` 读 16 字节，一条 `paddq` 加到唯一的累加器。`paddq` 延迟 1 周期，所以依赖下界是每 16 字节 1 周期，即 4 cycles/block。我们用 `perf stat -e cycles:u,task-clock` 测得这个循环运行时的平均频率为 2.796 GHz。16 KiB 一次调用 379.8 ns，折合 379.8 × 2.796 / 256 = 4.15 cycles/block，即 0.0648 cycles/byte。换算回带宽为 2.796 / 0.0648 ≈ 43.1 GB/s，与基准报告的 43.15 GB/s 一致。

`sum_u64_avx512` 的四个下界如下。(i) 四条加法链，每条每轮前进 1 周期，每轮 4 块，依赖下界 0.25 cycles/block。(ii) 每块一次 64 字节 load。按 Intel 优化手册，本机的 Golden Cove 核每周期至多完成两次 512 位 load，执行资源与 L1 访存下界都是 0.5 cycles/block。(iii) 编译后的循环每轮 7 个融合 μop（4 条带内存操作数的 `vpaddq`、1 条多余的寄存器复制、指针加法、比较跳转），按每周期 6 个计约 0.29 cycles/block。四者最大为 0.5。测得的频率是 2.596 GHz，16 KiB 一次调用 66.67 ns，即 0.68 cycles/block。多出的部分来自调用、归约与循环外的准备，它们在 256 块上分摊。

把缓冲区起点移到 64 字节对齐处之后 16 字节，每次 load 都跨越两条 cache line，L1 的每次访问变成两次，访存下界升到 1.0 cycles/block。测得 115.2 ns，即 1.17 cycles/block。下表汇总这两个配置，单位都是 cycles/block，输入为 16 KiB，在 L1 中。

| 配置 | 依赖 | 执行资源 | 前端 | 访存 | 估计（最大值） | 实测 |
|---|---|---|---|---|---|---|
| `sum_u64_avx512`，对齐 | 0.25 | 0.5 | 0.29 | 0.5 | 0.5 | 0.68 |
| `sum_u64_avx512`，偏移 16 | 0.25 | 0.5 | 0.29 | 1.0 | 1.0 | 1.17 |

两行只有访存一列不同，估计随之从 0.5 变为 1.0，实测从 0.68 升到 1.17。实测比估计多出的 0.17 至 0.18 cycles/block 是模型忽略的调用与归约开销。

第 2 章的 `find_first_of_avx512` 是执行资源下界的例子。每块 4 次 `vpcmpeqb` 写 mask。按第 9 章 9.2 节的端口表，这条指令只能在 p5 上执行，每周期一条，下界就是 4 cycles/block。在 L1 中不命中时测得 4.07 cycles/block。它的 load 与 `sum_u64_avx512` 一样多，却慢 6 倍，因为支配项不同。

向量宽度除了 lane 数还改变其他量。128、256、512 位三个版本的指令数、尾部长度（不足一块的字节最多 15、31、63 个）、需要的累加器个数和寄存器压力都不同。

某些平台的频率还随指令混合变化：本节的 `perf stat` 测量中，`sum_u64_avx512` 的循环运行在 2.596 GHz，SSE2 的 `sum_u64_scalar` 与同样使用 512 位指令的 `find_first_of_avx512` 运行在 2.796 GHz。这个 7% 的差别只是本机此时的测量结果。"AVX-512 总降频"与"宽四倍就快四倍"都不能代替测量：`find_first_of_avx512` 是前一种说法的反例，10.6 节的 `sum_u64` 表显示后一种说法在 L1 与 LLC 工作集上都不成立。

## 10.4 端到端的 Amdahl 约束

kernel 的加速比不等于程序的加速比。设被优化的部分占原时间的比例为 p，它加速 s 倍，其余部分不变，则新时间是原来的 (1 - p) + p / s，总加速比是它的倒数。

```cpp file=kernels.hpp
constexpr double amdahl(double fraction, double speedup) {
  return 1.0 / ((1.0 - fraction) + fraction / speedup);
}
```

例如原程序 40% 的时间在扫描，扫描加速 4 倍。新时间是 0.6 + 0.4 / 4 = 0.7，总加速约 1/0.7 ≈ 1.43 倍。即使扫描变得无限快，总加速也不超过 1/0.6 ≈ 1.67 倍。若剩下的 60% 是内存分配、数字转换或构建 DOM，继续优化分类器的收益会越来越小。

`kernels.hpp` 中的 `static_assert` 在编译期核对了本节与练习 `amdahl` 的数字，`Ch10.Amdahl` 在运行时再查一遍，并检查 s 为无穷大时的上限。报告 SIMD 优化时，kernel 时间和端到端时间要一起给出，并写出 p 是怎样测得的，例如用 `perf record` 采样，报告扫描函数占全部样本的比例。

## 10.5 基准设计

`bench.cpp` 回答三类问题，每类用自己的单位。

(i) 工作集扫描。`sum_u64` 与 `copy` 的每个实现在工作集 16 KiB、256 KiB、4 MiB、64 MiB、512 MiB 上各测一次，报告 GB/s。每次迭代把整个缓冲区扫一遍：缓冲区装得进某级缓存时，第二次迭代起读取来自该级缓存，大于 LLC 时，每一遍都把上一遍读入的 line 挤出去。第 0 章的基准用另一种做法，固定每次调用的长度，轮换多个块来扩大工作集。那种做法适合"调用长度"与"工作集"要分开控制的场合。本章 kernel 的调用长度就是工作集，一个缓冲区更简单。`copy` 的工作集是输入加输出，即参数的 2 倍，512 MiB 一档共占 1 GiB。

(ii) 早退搜索。第 2 章的 `find_first_of` 在 16 KiB 的输入中查找，命中位置取 64、4096 与不命中。它在命中处返回，之后的字节不读，所以拿缓冲区全长除时间会制造虚假的吞吐量。我们用 `state.counters` 报告实际扫描量：

```cpp file=bench.cpp
  // 契约要求检查的字节数：命中位置及其之前的字节，不命中时为全长。
  const double scanned = hit == miss ? find_bytes : static_cast<double>(hit) + 1;
  const auto iters = static_cast<double>(state.iterations());
  state.counters["scanned_bytes"] = scanned;
  state.counters["scanned_per_second"] = Counter(iters * scanned, Counter::kIsRate);
  // 错误口径，只作对照：拿缓冲区全长除时间。
  state.counters["buffer_per_second"] = Counter(iters * find_bytes, Counter::kIsRate);
```

`scanned_bytes` 是契约要求检查的字节数，命中位置为 64 时是 65。AVX-512 实现按 64 字节一块读，此时读了 128 字节，所以按实现计的读取量略多于这个数。`Counter::kIsRate` 让 Google Benchmark 把计数除以时间。`buffer_per_second` 是故意保留的错误口径，用来在结果中对照。

(iii) 短调用。第 0 章的 `count_equal` 在 n = 16 与 64 时只报 ns/调用，不设 `SetBytesProcessed`。

另有 `sum_u64` 在 16 KiB、偏移 16 字节的两个对照配置。主体共 32 个配置，练习 `pointer_chase` 另有 5 个，未完成时显示"练习 pointer_chase 未完成"并跳过。

三处细节决定了数字测的是什么。第一，对齐。malloc 只保证 16 字节对齐，不加控制时 64 字节的 load 是否跨 line 取决于分配器。在一次未控制对齐的运行中，`sum_u64_avx512` 在 16 KiB 上测得 117 ns，与 10.3 节偏移 16 的 115.2 ns 相近。`Buffer` 因此把起点放在 64 字节对齐处之后指定的偏移：

```cpp file=bench.cpp
  Buffer(std::size_t count, std::size_t offset)
      : storage_(count + (64 + offset) / sizeof(T) + 1) {
    const auto addr = reinterpret_cast<std::uintptr_t>(storage_.data());
    const std::size_t skip = ((64 - addr % 64) % 64 + offset) / sizeof(T);
    view_ = std::span<T>(storage_.data() + skip, count);
```

构造函数多分配 `(64 + offset) / sizeof(T) + 1` 个元素作余量。`skip` 是从 `storage_` 起点到下一个 64 字节边界的字节数加上 `offset`，再换算成元素个数。例如 `T = std::uint64_t`、`storage_.data()` 的地址模 64 余 16、`offset = 16` 时，到边界的距离是 48 字节，`skip = (48 + 16) / 8 = 8`。`view_` 于是从 `storage_` 之后 64 字节处开始，这个地址模 64 仍余 16，即对齐处之后 16 字节。代码假定 `offset` 是 `sizeof(T)` 的倍数，本章只用 0 与 16。

第二，首次访问。新分配的页在第一次写入时才发生缺页中断。`Buffer` 在构造时写满整个缓冲区，缺页发生在计时之前。第三，内容。`sum_u64` 与 `copy` 的执行路径与数据无关，所以填充用便宜的确定性序列，512 MiB 的准备不必调用随机数发生器。

## 10.6 本机测量与解读

下表是一次完整运行的中位数。环境：Intel Xeon Gold 5418Y，GCC 14.2，Release（`-O3`），Google Benchmark 1.7.0，`taskset -c 30` 固定在第二路的一个核上，10 次重复并随机交错。CPU 频率调节为 `powersave`，未关闭睿频。测量时机器上有其他用户的负载（load average 约 6，共 96 个逻辑 CPU），其中两个基准进程运行在第一路。表中的变异系数除标注外都在 5% 以内。

`sum_u64`，单位 GB/s（10^9 字节每秒）：

| 工作集 | scalar（SSE2） | avx512 | avx512 / scalar |
|---|---|---|---|
| 16 KiB（L1d） | 43.15 | 245.87 | 5.70 |
| 256 KiB（L2） | 44.51 | 131.21 | 2.95 |
| 4 MiB（LLC） | 30.02 | 29.82 | 0.99 |
| 64 MiB | 19.39 | 24.00 | 1.24 |
| 512 MiB | 14.18 | 18.47 | 1.30 |
| 16 KiB，偏移 16 | 43.18 | 142.25 | 3.29 |

`copy`，单位 GB/s，按输入字节计：

| 工作集（输入） | memcpy | avx512 | avx512_stream |
|---|---|---|---|
| 16 KiB | 158.44 | 136.11 | 19.29 |
| 256 KiB | 37.91 | 36.38 | 21.56 |
| 4 MiB | 11.39（变异系数 9%） | 11.47 | 12.89（变异系数 14%） |
| 64 MiB | 15.30 | 7.84 | 14.66 |
| 512 MiB | 13.06 | 7.21 | 11.36 |

从 `sum_u64` 表可以读出三点，它们对应 10.1 节"数据来自哪一级"。(i) 在 L1 中 `avx512` 比 SSE2 快 5.7 倍，到 LLC 时两者相同，约 30 GB/s。这时两者都受单核从 LLC 取数的带宽限制，计算上的差别被访存时间遮盖。(ii) 超过 LLC 后 `avx512` 仍快 24% 到 30%。我们没有查明原因，一种可能是更快发出的请求让核心保持了更多在途 miss，这需要计数器证据。(iii) 64 MiB 比 512 MiB 快。64 MiB 只比 45 MiB 的 LLC 大约 40%，我们推测仍有一部分读取命中 LLC，但没有用计数器核实。

从 `copy` 表可以读出两点，它们对应 10.2 节的流量口径。(i) 512 MiB 上 `avx512_stream` 是普通 store 的 1.58 倍，接近 3n / 2n = 1.5 的流量比。memcpy 在 64 MiB 以上同样走 non-temporal 路径，所以与 `avx512_stream` 接近。(ii) 16 KiB 上 `avx512_stream` 慢 7 倍，每一遍的输出都被送往内存，下一遍的写入不能在缓存中完成。

早退搜索与短调用（`find_first_of` 与 `count_equal` 另测一次，条件相同）：

| 配置 | ns/调用 | 实际扫描字节 | 按扫描量 GB/s | 按缓冲区全长 GB/s |
|---|---|---|---|---|
| `find_first_of`，命中 64 | 5.02 | 65 | 13.0 | 3270 |
| `find_first_of`，命中 4096 | 94.6 | 4097 | 43.3 | 173 |
| `find_first_of`，不命中 | 373 | 16384 | 44.0 | 44.0 |
| `count_equal`，n = 16 | 10.02 | | | |
| `count_equal`，n = 64 | 2.70 | | | |

按缓冲区全长计，命中 64 的配置有 3.27 TB/s，比本机任何一级缓存都快，这个数字只说明分母错了。按实际扫描量计，长扫描稳定在约 44 GB/s，即 10.3 节的 4 cycles/block。命中 64 时只有 13 GB/s，因为广播 needle、函数调用和提取位置的固定开销摊在两块上。

`count_equal` 在 n = 16 时比 n = 64 慢，因为 AVX-512 实现对不足 64 字节的输入全部走标量尾部。若换算为 GB/s，两个配置分别是 1.6 与 23.7 GB/s，这个比例反映的是固定开销与尾部策略，与带宽无关。所以短调用只报 ns/调用。

这两张表也是练习 `cache_vs_stream` 的材料。每条测量按第 0 章 0.7 节的实验记录卡记录，本章特别要写明三项：数据驻留在哪一级（工作集与是否轮换），对齐与偏移，以及计时范围是否包含准备与缺页。

## 10.7 测试矩阵

本教程各章的正确性测试都按下表设计。每个维度要有代表样本，不必穷举整个笛卡尔积。B 是一块的字节数。

| 维度 | 最低覆盖 | 能发现的问题 |
|---|---|---|
| 长度 | 0..2B+1，再加几 KB、几 MB，必要时大于 LLC | 空输入、尾部、整块边界 |
| 地址偏移 | 0..63，以及页末附近 | 对齐假设、跨 line、越界读写 |
| 输出容量 | 恰好够、明确不足 | 越界写（overstore）、容量契约 |
| 选择 mask | 8 或 16 个元素时穷举 | 压缩顺序与计数 |
| 字符分类 | 全部 256 个字节值 | 有符号解释、查表误分类 |
| 流式状态 | 多种切块方式，含逐字节喂入 | 遗漏跨块状态、结束时的状态 |
| 语义异常 | 每种非法输入的边界 | 快速路径漏掉验证 |
| 别名 | 不重叠、契约允许的原地调用 | 提前覆盖尚未读取的输入 |
| 内容分布 | 普通、随机、重复、特殊字符密集 | 依赖数据的分支与快速路径 |
| 早退位置 | 首部命中、尾部命中、不命中 | 提前返回与扫描到底两条路径 |

长度一行取 0..2B+1，是为了让整块主循环分别执行 0 次、1 次和 2 次。0..B-1 只走尾部，B..2B-1 走一次主循环并遍历全部可能的尾部长度，2B 与 2B+1 走两次主循环，后接空尾部与 1 字节的尾部。以 AVX-512 的 B = 64 为例，长度 0..129 就覆盖了这三种情形。

保护页测试与 sanitizer 互补。保护页捕获越过页边界的真实访问，sanitizer 检查对象边界和其他语言层错误。故意越界在某台机器上没有崩溃，不能当作正确的证据。

## 10.8 必须能推翻的五个预测

下面五个预测都很常见，每一个都有反例。能给出反例，说明对成本的理解没有停留在一个变量上。

- "shuffle 更少，所以一定更快。"若减少的 shuffle 换来了更长的关键路径，或把压力移到另一个已饱和的执行端口，结果反而更慢。第 8、9 章给出了这两类反例的分析方法。
- "branchless，所以与输入无关。"10.6 节的 `sum_u64` 没有依赖数据的分支，AVX-512 版本的吞吐量却随工作集变化 13 倍。输出个数随输入变化的 kernel（例如第 5 章的过滤）还要为写出付费。
- "SIMD 更宽，所以更快。"10.6 节中 512 位的 `sum_u64` 在 LLC 工作集上与 128 位版本相同。`count_equal` 在 n = 16 时全部走尾部，宽度不起作用。
- "只保留一个状态 bit 就够。"构造两个前缀，它们在这一位上相同、后续行为不同，例如字符串中以一个反斜杠结尾和以两个反斜杠结尾的前缀，即可推翻（第 6、12 章）。
- "kernel 快四倍，所以应用也快四倍。"10.4 节的计算给出反例：占 40% 的扫描加速 4 倍，总加速约 1.43 倍。

## 测试

`test.cpp` 把每个实现与标量参考或输入本身对照，覆盖 10.7 节表中与本章有关的维度。

(i) 长度。`SumU64Lengths` 与 `CopyLengthsAndSentinels` 取长度 0..200，跨过 NEON 的 16 字节块、AVX-512 的 64 字节块和 256 字节一轮展开的边界，再加 4099、65536 与 1 MiB + 13。`SumU64HandExamples` 检查手算的 6 与回绕后的 1，`SumU64Lengths` 另用 1000 个 2^64 - 1 检查每个累加器的回绕。

(ii) 哨兵与偏移。复制测试把输出放在两侧各 64 字节、填满 `0xA5` 的缓冲区中，检查内容后再确认两侧哨兵未被改写。`CopyOutputOffsets` 让输出起点遍历 0..63，`avx512_stream` 的头部长度随之从 0 变到 63。

(iii) 保护页。`GuardPage` 让 `copy` 的输入末端、输出末端分别紧贴不可访问页，再让 `sum_u64` 的输入紧贴它，任何多读或多写一个字节都会触发 SIGSEGV。

(iv) 数值与构造。`Amdahl` 检查 10.4 节的数字和两个端点。`MakeCycleVisitsEveryNodeOnce` 检查 `make_cycle` 生成的数组确实是一个经过全部节点的环，练习和基准都依赖这一点。

本机 Release 构建约 0.03 秒，ASan/UBSan 的 Debug 构建约 0.4 秒，qemu 下约 0.1 秒。NEON 实现已在 qemu 下验证正确性，本章不给 NEON 性能结论。

## 练习

#### 练习 `pointer_chase`（推荐）

在 `exercises.cpp` 中实现 `chase`：从下标 0 出发执行 `steps` 次 `i = next[i]`，返回最后的 `i`。手算例子：`next = {2, 0, 3, 1}` 构成环 0 → 2 → 3 → 1 → 0，所以 `steps` 取 0..5 时结果依次是 0、2、3、1、0、2。完成后 `Ch10Exercise.PointerChase` 会从 skipped 变为实际检查。

然后运行 `ch10_bench --benchmark_filter=chase`。基准用 `make_cycle` 把工作集中的每条 cache line 作为一个节点，按随机顺序连成一个环，每次迭代走完一圈，`time_per_step` 是每步的时间。画出五个工作集上的每步延迟，标出 L1、L2、LLC 与内存四个台阶，并用 `perf stat` 测得的频率把 L1 与 L2 两档换算成周期数。再说明为什么随机顺序是必要的：若节点按地址顺序相连，硬件预取会提前取回下一条 line。最后解释为什么本机的 512 MiB 一档基本不含 TLB miss 的代价，以及怎样用 `madvise(MADV_NOHUGEPAGE)` 构造一个对照。

#### 练习 `stream_store`（实践）

运行 `ch10_bench --benchmark_filter='copy/avx512'`，比较 `copy/avx512` 与 `copy/avx512_stream` 在五个工作集上的结果。用 10.2 节的流量口径解释 512 MiB 上的比值，再解释 16 KiB 与 256 KiB 上 `avx512_stream` 为什么更慢。接着用 `perf stat -e l2_lines_in.all:u` 分别统计两个版本复制 512 MiB 时每条 line 填入 L2 的次数（提示：先运行 0 次复制得到准备阶段的计数，再运行 10 次，取差值）。最后在 `copy_avx512_stream` 中去掉 `_mm_sfence()`，说明单线程测试为什么发现不了这个错误，以及什么样的多线程程序会出错。

#### 练习 `cache_vs_stream`（思考）

同一个程序优化后，在缓存内的输入上快两倍，在流式输入上只快 5%。说明这两个结果为什么并不矛盾，并用 10.6 节 `sum_u64` 表中 16 KiB 与 4 MiB 两行的数字举出本机的同类现象。报告这类优化时应该给出哪两个使用场景的数字。

#### 练习 `amdahl`（思考）

原程序中占 80% 时间的部分加速 4 倍，其余不变，求总加速比。再求这部分无限快时总加速比的上限。用 `amdahl` 核对你的答案。

## 本章 intrinsic

| 操作 | AVX-512 | NEON |
|---|---|---|
| 非对齐读写 | `_mm512_loadu_si512` / `_mm512_storeu_si512` | `vld1q_u8`、`vld1q_u64` / `vst1q_u8` |
| 64 位加法 | `_mm512_add_epi64` | `vaddq_u64` |
| 横向归约 | `_mm512_store_si512` 存出 8 个 lane 后标量相加（见 10.2 节） | `vaddvq_u64` |
| non-temporal store | `_mm512_stream_si512`（目的地址 64 字节对齐） | 无 ACLE intrinsic，Clang 的 `__builtin_nontemporal_store` 生成 `stnp` |
| store 屏障 | `_mm_sfence` | 本章未使用 |

表中 non-temporal store 一行两种 ISA 不对称。本机用 zig 0.13 自带的 Clang 18 编译 `__builtin_nontemporal_store` 写 `uint8x16_t`，得到一条 `stnp d0, d1, [x0]`。本章的 NEON 版本只用普通 store。

## 延伸阅读

- [Intel 64 and IA-32 Architectures Optimization Reference Manual](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)：读内存子系统一章中关于写合并、non-temporal store 和硬件预取的说明，以及各代核心的缓存带宽与延迟表。
- [What Every Programmer Should Know About Memory（Ulrich Drepper）](https://people.freebsd.org/~lstewart/articles/cpumemory.pdf)：第 3 至 6 节讲缓存层次、TLB 与 non-temporal 访问，其中的指针追逐实验与本章练习同构。
- [uops.info](https://uops.info/)：按指令和微架构查延迟、吞吐量与可用端口，用于计算每块成本模型中的执行资源下界。
- [Google Benchmark 用户指南](https://github.com/google/benchmark/blob/main/docs/user_guide.md)：自定义计数器（`kIsRate`、`kInvert`）、重复与随机交错等选项。
- [glibc tunables](https://www.gnu.org/software/libc/manual/html_node/Hardware-Capability-Tunables.html)：`x86_non_temporal_threshold` 等决定 memcpy 实现选择的参数。
