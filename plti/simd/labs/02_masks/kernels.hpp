#pragma once
// 第 2 章：比较、mask 与位置提取。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace simd::ch02 {
// 把紧凑位图 m 中每个置位的下标加上 base，按递增顺序写到 out，返回写出的个数。
// 要求 out 至少能容纳 popcount(m) 项。循环次数等于 popcount(m)，与 64 无关。
inline std::size_t emit_positions(std::uint64_t m, std::size_t base, std::size_t *out) {
  std::size_t k = 0;
  while (m != 0) {
    // 循环条件保证 m != 0，countr_zero 的结果因此落在 0..63。
    out[k++] = base + static_cast<std::size_t>(std::countr_zero(m));
    m &= m - 1; // 清掉最低的置位
  }
  return k;
}

// 在 input 中找第一个等于 needles 中某个字节的位置，找不到时返回 input.size()。
// 前置条件：needles.size() <= 4。多于 4 个时原生实现只看前 4 个，属于契约之外。
// needles 为空时返回 input.size()。input 为空时不读 input 的任何字节。
using FindFirstFn = std::size_t(Bytes input, Bytes needles);
std::size_t find_first_of_scalar(Bytes input, Bytes needles);
// 每 64 字节一块：比较、合并 mask，立即测试并提取首个位置。
std::size_t find_first_of_avx512(Bytes input, Bytes needles);
// 只用于基准中的策略对比：每 4 块先合并成一个存在性测试，命中后再逐块提取。
std::size_t find_first_of_avx512_probe(Bytes input, Bytes needles);
// 每 16 字节一块：先用 vmaxvq_u8 判断存在，命中后再用 nibble_mask 提取。
std::size_t find_first_of_neon(Bytes input, Bytes needles);

// 原生实现总是做 4 次比较。needles 不足 4 个时，用最后一个补齐到 4 个，
// 重复比较同一个字节不改变 OR 的结果。要求 needles 非空。
inline std::uint8_t padded_needle(Bytes needles, std::size_t j) {
  return needles[std::min(j, needles.size() - 1)];
}

inline std::vector<Impl<FindFirstFn>> find_first_of_impls() {
  std::vector<Impl<FindFirstFn>> v{{"scalar", find_first_of_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", find_first_of_avx512});
    v.push_back({"avx512_probe", find_first_of_avx512_probe});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", find_first_of_neon});
#endif
  return v;
}

// ---- 练习 ----
// find_all_of（推荐）：按递增顺序返回 input 中所有等于 needles 中某个字节的位置。
// 前置条件同 find_first_of。
using FindAllFn = std::vector<std::size_t>(Bytes input, Bytes needles);
std::vector<std::size_t> find_all_of_scalar(Bytes input, Bytes needles);
std::vector<std::size_t> find_all_of_avx512(Bytes input, Bytes needles);
std::vector<std::size_t> find_all_of_neon(Bytes input, Bytes needles);

// positions_of（find_all_of 的一部分）：m 是 nibble_mask 的输出格式，lane i 对应
// bit 4i..4i+3，四位同为 0 或同为 1。按递增顺序把每个为 1 的 lane 的 base + i 写到 out，
// 每个 lane 只写一次，返回写出的个数。只做标量位运算，所以在 x86 上同样可以测试。
std::size_t positions_of(std::uint64_t m, std::size_t base, std::size_t *out);

inline std::vector<Impl<FindAllFn>> find_all_of_impls() {
  std::vector<Impl<FindAllFn>> v{{"scalar", find_all_of_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", find_all_of_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", find_all_of_neon});
#endif
  return v;
}

// count_of（实践）：只统计命中个数，不提取位置。前置条件同 find_first_of。
std::size_t count_of_scalar(Bytes input, Bytes needles);
std::size_t count_of_native(Bytes input, Bytes needles);
} // namespace simd::ch02
