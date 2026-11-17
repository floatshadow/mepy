#pragma once
// 第 1 章：元素语义、整数范围与转换。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <cstdint>
#include <span>
#include <vector>

namespace simd::ch01 {
// 把 in 中的 ASCII 'A'..'Z' 改为小写，其余字节原样写到 out。
// 要求 out.size() >= in.size()，in 与 out 相同或完全不重叠。
using LowerFn = void(Bytes in, MutableBytes out);
void lower_ascii_scalar(Bytes in, MutableBytes out);
void lower_ascii_avx512(Bytes in, MutableBytes out);
void lower_ascii_neon(Bytes in, MutableBytes out);

// 把 in 的每个字节当作 0..255 的无符号数求和。
using SumFn = std::uint64_t(Bytes in);
std::uint64_t sum_bytes_scalar(Bytes in);
std::uint64_t sum_bytes_avx512(Bytes in);
std::uint64_t sum_bytes_neon(Bytes in);

inline std::vector<Impl<LowerFn>> lower_ascii_impls() {
  std::vector<Impl<LowerFn>> v{{"scalar", lower_ascii_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", lower_ascii_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", lower_ascii_neon});
#endif
  return v;
}

inline std::vector<Impl<SumFn>> sum_bytes_impls() {
  std::vector<Impl<SumFn>> v{{"scalar", sum_bytes_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", sum_bytes_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", sum_bytes_neon});
#endif
  return v;
}

// ---- 练习 ----
// narrow_saturate（推荐）：把每个 uint16 收窄为 uint8，超过 255 的值饱和为 255。
// 要求 out.size() >= in.size()。
using NarrowFn = void(std::span<const std::uint16_t> in, MutableBytes out);
void narrow_saturate_scalar(std::span<const std::uint16_t> in, MutableBytes out);
void narrow_saturate_avx512(std::span<const std::uint16_t> in, MutableBytes out);
void narrow_saturate_neon(std::span<const std::uint16_t> in, MutableBytes out);

inline std::vector<Impl<NarrowFn>> narrow_saturate_impls() {
  std::vector<Impl<NarrowFn>> v{{"scalar", narrow_saturate_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", narrow_saturate_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", narrow_saturate_neon});
#endif
  return v;
}

// sum_signed_bytes（实践）：把每个字节当作 int8_t（-128..127）求和。
std::int64_t sum_signed_bytes_scalar(Bytes in);
std::int64_t sum_signed_bytes_native(Bytes in);
} // namespace simd::ch01
