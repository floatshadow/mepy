#pragma once
// 第 8 章：延迟、吞吐量与独立依赖链。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <cstdint>
#include <span>
#include <vector>

namespace simd::ch08 {
// 返回 in 中全部元素之和。sum_scalar 从左到右逐个相加，它的加法顺序就是参考顺序。
// 其他实现改变加法顺序。若每个元素都是整数值，且任意若干元素之和的绝对值不超过 2^24，
// 则每次加法都没有舍入，各实现与 sum_scalar 逐位相同。
using SumFn = float(std::span<const float> in);
float sum_scalar(std::span<const float> in);
// sum_avx512_K：K 个 __m512 累加器，每轮读 16 * K 个 float。
float sum_avx512_1(std::span<const float> in);
float sum_avx512_2(std::span<const float> in);
float sum_avx512_4(std::span<const float> in);
float sum_avx512_8(std::span<const float> in);
float sum_avx512_16(std::span<const float> in);
// 对照：每轮读 4 个向量，但都加到同一个累加器上，仍是一条依赖链。
float sum_avx512_unroll4(std::span<const float> in);
// sum_neon_K：K 个 float32x4_t 累加器，每轮读 4 * K 个 float。
float sum_neon_1(std::span<const float> in);
float sum_neon_2(std::span<const float> in);
float sum_neon_4(std::span<const float> in);
float sum_neon_8(std::span<const float> in);
float sum_neon_unroll4(std::span<const float> in);

inline std::vector<Impl<SumFn>> sum_impls() {
  std::vector<Impl<SumFn>> v{{"scalar", sum_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512_1", sum_avx512_1});
    v.push_back({"avx512_2", sum_avx512_2});
    v.push_back({"avx512_4", sum_avx512_4});
    v.push_back({"avx512_8", sum_avx512_8});
    v.push_back({"avx512_16", sum_avx512_16});
    v.push_back({"avx512_unroll4", sum_avx512_unroll4});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon_1", sum_neon_1});
  v.push_back({"neon_2", sum_neon_2});
  v.push_back({"neon_4", sum_neon_4});
  v.push_back({"neon_8", sum_neon_8});
  v.push_back({"neon_unroll4", sum_neon_unroll4});
#endif
  return v;
}

// ---- 练习 ----
// dot_chains（推荐）：返回 sum_i a[i] * b[i]，要求 a.size() == b.size()。
// dot_scalar 用一个累加器从左到右计算。原生版本用 K 个累加器与 FMA。
// 与 sum 相同，整数值输入且所有乘积与部分和的绝对值不超过 2^24 时逐位相同。
using DotFn = float(std::span<const float> a, std::span<const float> b);
float dot_scalar(std::span<const float> a, std::span<const float> b);
float dot_avx512_1(std::span<const float> a, std::span<const float> b);
float dot_avx512_2(std::span<const float> a, std::span<const float> b);
float dot_avx512_4(std::span<const float> a, std::span<const float> b);
float dot_avx512_8(std::span<const float> a, std::span<const float> b);
float dot_neon_1(std::span<const float> a, std::span<const float> b);
float dot_neon_2(std::span<const float> a, std::span<const float> b);
float dot_neon_4(std::span<const float> a, std::span<const float> b);
float dot_neon_8(std::span<const float> a, std::span<const float> b);

inline std::vector<Impl<DotFn>> dot_impls() {
  std::vector<Impl<DotFn>> v{{"scalar", dot_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512_1", dot_avx512_1});
    v.push_back({"avx512_2", dot_avx512_2});
    v.push_back({"avx512_4", dot_avx512_4});
    v.push_back({"avx512_8", dot_avx512_8});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon_1", dot_neon_1});
  v.push_back({"neon_2", dot_neon_2});
  v.push_back({"neon_4", dot_neon_4});
  v.push_back({"neon_8", dot_neon_8});
#endif
  return v;
}

// u64_chain（实践）：K 条独立的线性同余链。链 k（0 <= k < K）从 seed + k 出发，
// 每步 x = x * kLcgMul + kLcgAdd（模 2^64），共走 steps 步。返回 K 个终值的异或。
// 每条链的下一步依赖上一步的乘法结果，编译器不能像整数求和那样重排它。
inline constexpr std::uint64_t kLcgMul = 6364136223846793005u;
inline constexpr std::uint64_t kLcgAdd = 1442695040888963407u;
using LcgFn = std::uint64_t(std::uint64_t seed, std::size_t steps);
std::uint64_t lcg_chains_1(std::uint64_t seed, std::size_t steps);
std::uint64_t lcg_chains_2(std::uint64_t seed, std::size_t steps);
std::uint64_t lcg_chains_4(std::uint64_t seed, std::size_t steps);
std::uint64_t lcg_chains_8(std::uint64_t seed, std::size_t steps);
} // namespace simd::ch08
