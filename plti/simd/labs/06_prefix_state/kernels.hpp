#pragma once
// 第 6 章：前缀计算与块级状态。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <cstdint>
#include <span>
#include <vector>

namespace simd::ch06 {
// ---- delta 解码：uint32 上的 inclusive 前缀和 ----
// out[i] = carry + in[0] + ... + in[i]，按模 2^32 回绕。返回最后一个输出值，
// 空输入返回 carry，它就是下一个 chunk 的 carry。
// 要求 out.size() >= in.size()，in 与 out 相同或完全不重叠。
using DeltaFn = std::uint32_t(std::span<const std::uint32_t> in, std::span<std::uint32_t> out,
                              std::uint32_t carry);
std::uint32_t delta_decode_scalar(std::span<const std::uint32_t> in,
                                  std::span<std::uint32_t> out, std::uint32_t carry);
std::uint32_t delta_decode_avx512(std::span<const std::uint32_t> in,
                                  std::span<std::uint32_t> out, std::uint32_t carry);
std::uint32_t delta_decode_neon(std::span<const std::uint32_t> in, std::span<std::uint32_t> out,
                                std::uint32_t carry);

inline std::vector<Impl<DeltaFn>> delta_decode_impls() {
  std::vector<Impl<DeltaFn>> v{{"scalar", delta_decode_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512", delta_decode_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", delta_decode_neon});
#endif
  return v;
}

// ---- 位图上的 prefix XOR ----
// 输出的 bit i 是 q 的 bit 0..i 的 XOR（inclusive，含位置 i 本身）。
// prefix_xor 与 prefix_xor_clmul 供第 12 章复用。
using PrefixXorFn = std::uint64_t(std::uint64_t q);
std::uint64_t prefix_xor_serial(std::uint64_t q); // 逐位参考实现
std::uint64_t prefix_xor(std::uint64_t q);        // shift-doubling，可移植
std::uint64_t prefix_xor_clmul(std::uint64_t q);  // x86 PCLMULQDQ，仅 x86-64 定义

inline std::vector<Impl<PrefixXorFn>> prefix_xor_impls() {
  std::vector<Impl<PrefixXorFn>> v{{"serial", prefix_xor_serial}, {"shift", prefix_xor}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::pclmul()) {
    v.push_back({"clmul", prefix_xor_clmul});
  }
#endif
  return v;
}

// 一块位图的 prefix XOR。只有 bits 的低 width 位有效，width 属于 0..64。
// carry 是块开始前的状态。输出 bits 的低 width 位是各位置的状态（含该位置的翻转），
// 高位为零。输出 carry 是块末状态。
struct Prefix {
  std::uint64_t bits;
  bool carry;
};
Prefix prefix_xor_block(std::uint64_t bits, unsigned width, bool carry);

// ---- 单类型括号的状态转换摘要 ----
// delta 是 '(' 个数减 ')' 个数。min_prefix 是所有前缀（含空前缀）深度变化的最小值，
// 所以 min_prefix <= 0。其他字节不改变深度。
struct Summary {
  int delta;
  int min_prefix;
  bool operator==(const Summary &) const = default;
};
inline constexpr Summary identity_summary{0, 0};
// 先处理 a 再处理 b 的摘要。满足结合律，identity_summary 是单位元。
Summary combine(Summary a, Summary b);
Summary summarize(Bytes in);
// 以深度 entry_depth 进入，深度从不低于 0，并且结束时回到 0。
bool balanced(Summary s, int entry_depth);

// ---- 练习 ----
// bracket_tree（推荐）：按 cut_points 把 in 切成若干块，分别 summarize，再按 tree 指定的
// 合并树合并。cut_points 单调不减，元素属于 0..in.size()。k 个切点给出 k + 1 块，
// 块可以为空。结果必须等于 summarize(in)。
enum class Tree { left, right, balanced };
Summary summarize_chunks(Bytes in, std::span<const std::size_t> cut_points, Tree tree);

// prefix_sum_u8（实践）：out[i] = in[0] + ... + in[i]，按模 256 回绕。
// 要求 out.size() >= in.size()，in 与 out 相同或完全不重叠。
using PrefixSumU8Fn = void(Bytes in, MutableBytes out);
void prefix_sum_u8_scalar(Bytes in, MutableBytes out);
void prefix_sum_u8_avx512(Bytes in, MutableBytes out);
void prefix_sum_u8_neon(Bytes in, MutableBytes out);

inline std::vector<Impl<PrefixSumU8Fn>> prefix_sum_u8_impls() {
  std::vector<Impl<PrefixSumU8Fn>> v{{"scalar", prefix_sum_u8_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", prefix_sum_u8_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", prefix_sum_u8_neon});
#endif
  return v;
}
} // namespace simd::ch06
