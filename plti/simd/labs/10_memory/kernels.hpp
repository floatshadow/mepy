#pragma once
// 第 10 章：内存、向量宽度与测量设计。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

namespace simd::ch10 {
// 返回 in 中全部元素之和，按模 2^64 回绕。每个元素只读一次，不写内存。
using SumFn = std::uint64_t(std::span<const std::uint64_t> in);
std::uint64_t sum_u64_scalar(std::span<const std::uint64_t> in);
std::uint64_t sum_u64_avx512(std::span<const std::uint64_t> in);
std::uint64_t sum_u64_neon(std::span<const std::uint64_t> in);

// 把 in 复制到 out 的前 in.size() 个字节，不写 out 的其余字节。
// 要求 out.size() >= in.size()，in 与 out 不重叠。
using CopyFn = void(Bytes in, MutableBytes out);
// 基线：调用 std::memcpy。glibc 在运行时按长度和 CPU 选择实现，它本身已经向量化。
void copy_memcpy(Bytes in, MutableBytes out);
void copy_avx512(Bytes in, MutableBytes out);
// 主循环用 non-temporal store。先用 memcpy 写到 out 的 64 字节对齐处，再开始流式写。
void copy_avx512_stream(Bytes in, MutableBytes out);
void copy_neon(Bytes in, MutableBytes out);

inline std::vector<Impl<SumFn>> sum_u64_impls() {
  std::vector<Impl<SumFn>> v{{"scalar", sum_u64_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512", sum_u64_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", sum_u64_neon});
#endif
  return v;
}

inline std::vector<Impl<CopyFn>> copy_impls() {
  std::vector<Impl<CopyFn>> v{{"memcpy", copy_memcpy}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512", copy_avx512});
    v.push_back({"avx512_stream", copy_avx512_stream});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", copy_neon});
#endif
  return v;
}

// Amdahl 约束：占原时间 fraction 的部分加速 speedup 倍、其余部分不变时，整个程序的加速比。
constexpr double amdahl(double fraction, double speedup) {
  return 1.0 / ((1.0 - fraction) + fraction / speedup);
}
// 10.4 节的两个例子。浮点除法有舍入，所以只检查到 1e-12。
static_assert(amdahl(0.4, 4.0) > 1.0 / 0.7 - 1e-12 && amdahl(0.4, 4.0) < 1.0 / 0.7 + 1e-12);
static_assert(amdahl(0.8, 4.0) > 2.5 - 1e-12 && amdahl(0.8, 4.0) < 2.5 + 1e-12);

// 指针追逐用的环：nodes 个节点位于下标 0, stride, 2*stride, ...，按 seed 决定的随机顺序
// 连成一个经过全部节点的环。返回长度 nodes * stride 的数组，非节点位置为 0。
// 要求 nodes >= 1 且 nodes * stride <= 2^32。
std::vector<std::uint32_t> make_cycle(std::size_t nodes, std::size_t stride, std::uint32_t seed);

// ---- 练习 ----
// pointer_chase（推荐）：从下标 0 出发执行 steps 次 i = next[i]，返回最后的 i。
// 要求从 0 出发经过的每个值都是 next 的合法下标。steps = 0 时返回 0，不读 next。
std::uint32_t chase(std::span<const std::uint32_t> next, std::size_t steps);
} // namespace simd::ch10
