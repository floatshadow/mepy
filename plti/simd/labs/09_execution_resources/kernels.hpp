#pragma once
// 第 9 章：执行资源与生成代码。
#include "04_classification/kernels.hpp"
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <cstddef>
#include <vector>

namespace simd::ch09 {
// 统计 in 中 JSON 结构标点（第 4 章的 is_structural_scalar）的个数。
// 各变体只读 in[0..n-1]。分类方式与展开量只改变生成的指令，不改变结果。
using CountFn = std::size_t(Bytes in);
std::size_t count_structural_scalar(Bytes in);

// lookup：第 4 章的两次查表。cmp：第 4 章的六次比较后 OR。
// uK：每轮处理 K 个 64 字节块，每块一个独立的计数累加器。剩余不足 K 块的整块逐块处理，
// 不足 64 字节的尾部用标量。
std::size_t count_lookup_avx512_u1(Bytes in);
std::size_t count_lookup_avx512_u2(Bytes in);
std::size_t count_lookup_avx512_u4(Bytes in);
std::size_t count_cmp_avx512_u1(Bytes in);
std::size_t count_cmp_avx512_u2(Bytes in);
std::size_t count_cmp_avx512_u4(Bytes in);
std::size_t count_lookup_neon_u1(Bytes in);
std::size_t count_lookup_neon_u2(Bytes in);
std::size_t count_lookup_neon_u4(Bytes in);
std::size_t count_cmp_neon_u1(Bytes in);
std::size_t count_cmp_neon_u2(Bytes in);
std::size_t count_cmp_neon_u4(Bytes in);

inline std::vector<Impl<CountFn>> count_structural_impls() {
  std::vector<Impl<CountFn>> v{{"scalar", count_structural_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512_lookup_u1", count_lookup_avx512_u1});
    v.push_back({"avx512_lookup_u2", count_lookup_avx512_u2});
    v.push_back({"avx512_lookup_u4", count_lookup_avx512_u4});
    v.push_back({"avx512_cmp_u1", count_cmp_avx512_u1});
    v.push_back({"avx512_cmp_u2", count_cmp_avx512_u2});
    v.push_back({"avx512_cmp_u4", count_cmp_avx512_u4});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon_lookup_u1", count_lookup_neon_u1});
  v.push_back({"neon_lookup_u2", count_lookup_neon_u2});
  v.push_back({"neon_lookup_u4", count_lookup_neon_u4});
  v.push_back({"neon_cmp_u1", count_cmp_neon_u1});
  v.push_back({"neon_cmp_u2", count_cmp_neon_u2});
  v.push_back({"neon_cmp_u4", count_cmp_neon_u4});
#endif
  return v;
}

// ---- 练习 ----
// mask_in_vector（推荐）：契约与 count_structural 相同。每块不把分类结果搬到通用寄存器，
// 而在向量寄存器中逐 lane 计数，循环结束（或计数器将要溢出）时才归约。
std::size_t count_mask_in_vector_avx512(Bytes in);
std::size_t count_mask_in_vector_neon(Bytes in);

inline std::vector<Impl<CountFn>> mask_in_vector_impls() {
  std::vector<Impl<CountFn>> v;
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", count_mask_in_vector_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", count_mask_in_vector_neon});
#endif
  return v;
}
} // namespace simd::ch09
