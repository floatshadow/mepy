#pragma once
// 第 21 章：进阶方向。完整实现 histogram 与最长公共前缀两个方向。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace simd::ch21 {
// 返回 in 中每个字节值的出现次数。重复值必须逐个计入。
using Histogram = std::array<std::uint64_t, 256>;
using HistogramFn = Histogram(Bytes in);
Histogram histogram_scalar(Bytes in);
Histogram histogram_scalar4(Bytes in);
Histogram histogram_avx512cd(Bytes in);

// NEON 没有 gather、scatter 与 conflict detection，AArch64 上只有两个标量版本。
inline std::vector<Impl<HistogramFn>> histogram_impls() {
  std::vector<Impl<HistogramFn>> v{{"scalar", histogram_scalar}, {"scalar4", histogram_scalar4}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512cd()) {
    v.push_back({"avx512cd", histogram_avx512cd});
  }
#endif
  return v;
}

// 返回 a 与 b 从头开始相等的字节数，结果不超过 min(a.size(), b.size())。
// 只读 a[0..min) 与 b[0..min)。a 与 b 可以重叠。
using CommonPrefixFn = std::size_t(Bytes a, Bytes b);
std::size_t common_prefix_scalar(Bytes a, Bytes b);
std::size_t common_prefix_avx512(Bytes a, Bytes b);
std::size_t common_prefix_neon(Bytes a, Bytes b);

inline std::vector<Impl<CommonPrefixFn>> common_prefix_impls() {
  std::vector<Impl<CommonPrefixFn>> v{{"scalar", common_prefix_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", common_prefix_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", common_prefix_neon});
#endif
  return v;
}

// 贪心 LZ77 解析的统计量。只统计，不输出编码。
struct LzStats {
  std::uint64_t candidates = 0;    // 调用 prefix 的次数
  std::uint64_t matches = 0;       // 输出的 match 个数
  std::uint64_t matched_bytes = 0; // 被 match 覆盖的字节数
  std::uint64_t literals = 0;      // 输出的 literal 个数
  // 粗略的编码大小：literal 1 字节，match 3 字节，每个 token 再加 1 个标志位。
  std::uint64_t encoded_bytes() const {
    return literals + 3 * matches + (literals + matches + 7) / 8;
  }
};
inline constexpr std::size_t lz_min_match = 4;
inline constexpr std::size_t lz_max_match = 258;
inline constexpr std::size_t lz_window = 1 << 16;
// 4 字节 hash 筛选候选，每个位置沿 hash 链至多验证 max_candidates 个候选。
// prefix 只影响速度，不影响结果：任何满足契约的 CommonPrefixFn 给出相同的 LzStats。
LzStats lz_greedy(Bytes in, CommonPrefixFn *prefix, unsigned max_candidates);

// ---- 练习 ----
// histogram_nibbles（推荐）：统计每个字节高 nibble（x >> 4）的 16 类直方图。
using NibbleHistogram = std::array<std::uint64_t, 16>;
using NibbleHistogramFn = NibbleHistogram(Bytes in);
NibbleHistogram histogram_nibbles_scalar(Bytes in);
NibbleHistogram histogram_nibbles_avx512(Bytes in);
NibbleHistogram histogram_nibbles_neon(Bytes in);

inline std::vector<Impl<NibbleHistogramFn>> histogram_nibbles_impls() {
  std::vector<Impl<NibbleHistogramFn>> v{{"scalar", histogram_nibbles_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", histogram_nibbles_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", histogram_nibbles_neon});
#endif
  return v;
}
} // namespace simd::ch21
