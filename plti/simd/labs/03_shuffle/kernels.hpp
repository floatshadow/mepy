#pragma once
// 第 3 章：Shuffle、局部边界与转置。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <cstdint>
#include <vector>

namespace simd::ch03 {
using Block16 = std::array<std::uint8_t, 16>;
using Block64 = std::array<std::uint8_t, 64>;
using Matrix4 = std::array<std::uint32_t, 16>; // 4×4，行主序：m[4 * r + c]
using Matrix8 = std::array<std::uint16_t, 64>; // 8×8，行主序：m[8 * r + c]

// 重排的定义：y[i] = x[index[i]]，i < y.size()。
// 要求 index.size() == y.size()，每个 index[i] < x.size()，y 与 x 不重叠。
void permute_scalar(Bytes x, Bytes index, MutableBytes y);

// ---- 64 字节整体反转：返回 out，out[i] = in[63 - i] ----
using Reverse64Fn = Block64(const Block64 &in);
Block64 reverse64_scalar(const Block64 &in);
Block64 reverse64_avx512bw(const Block64 &in);   // vpshufb + 子块交换
Block64 reverse64_avx512vbmi(const Block64 &in); // vpermb
Block64 reverse64_neon(const Block64 &in);       // 四个 16 字节反转，逆序存储

inline std::vector<Impl<Reverse64Fn>> reverse64_impls() {
  std::vector<Impl<Reverse64Fn>> v{{"scalar", reverse64_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512bw", reverse64_avx512bw});
  }
  if (cpu::avx512vbmi()) {
    v.push_back({"avx512vbmi", reverse64_avx512vbmi});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", reverse64_neon});
#endif
  return v;
}

// ---- 越界索引语义：每条指令一个标量模型和一个原生包装 ----
// vpshufb（_mm512_shuffle_epi8）：out[i] = index[i] 最高位为 1 ? 0
//                                       : table[(i & ~15) + (index[i] & 15)]
using PshufbFn = Block64(const Block64 &table, const Block64 &index);
Block64 pshufb_model(const Block64 &table, const Block64 &index);
Block64 pshufb_avx512bw(const Block64 &table, const Block64 &index);
// vpermb（_mm512_permutexvar_epi8）：out[i] = table[index[i] & 63]
using VpermbFn = Block64(const Block64 &table, const Block64 &index);
Block64 vpermb_model(const Block64 &table, const Block64 &index);
Block64 vpermb_avx512vbmi(const Block64 &table, const Block64 &index);
// TBL（vqtbl1q_u8）：out[i] = index[i] < 16 ? table[index[i]] : 0
using TblFn = Block16(const Block16 &table, const Block16 &index);
Block16 tbl_model(const Block16 &table, const Block16 &index);
Block16 tbl_neon(const Block16 &table, const Block16 &index);
// TBX（vqtbx1q_u8）：out[i] = index[i] < 16 ? table[index[i]] : dest[i]
using TbxFn = Block16(const Block16 &dest, const Block16 &table, const Block16 &index);
Block16 tbx_model(const Block16 &dest, const Block16 &table, const Block16 &index);
Block16 tbx_neon(const Block16 &dest, const Block16 &table, const Block16 &index);

inline std::vector<Impl<PshufbFn>> pshufb_impls() {
  std::vector<Impl<PshufbFn>> v{{"model", pshufb_model}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512bw", pshufb_avx512bw});
  }
#endif
  return v;
}

inline std::vector<Impl<VpermbFn>> vpermb_impls() {
  std::vector<Impl<VpermbFn>> v{{"model", vpermb_model}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512vbmi()) {
    v.push_back({"avx512vbmi", vpermb_avx512vbmi});
  }
#endif
  return v;
}

inline std::vector<Impl<TblFn>> tbl_impls() {
  std::vector<Impl<TblFn>> v{{"model", tbl_model}};
#if defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", tbl_neon});
#endif
  return v;
}

inline std::vector<Impl<TbxFn>> tbx_impls() {
  std::vector<Impl<TbxFn>> v{{"model", tbx_model}};
#if defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", tbx_neon});
#endif
  return v;
}

// ---- 4×4 uint32 原地转置：m[4 * r + c] 与 m[4 * c + r] 互换 ----
using Transpose4Fn = void(Matrix4 &m);
void transpose4x4_scalar(Matrix4 &m);
void transpose4x4_sse2(Matrix4 &m);
void transpose4x4_neon(Matrix4 &m);

inline std::vector<Impl<Transpose4Fn>> transpose4x4_impls() {
  std::vector<Impl<Transpose4Fn>> v{{"scalar", transpose4x4_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"sse2", transpose4x4_sse2}); // SSE2 是 x86-64 基线，无需检测
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", transpose4x4_neon});
#endif
  return v;
}

// ---- 练习 ----
// reverse_bytes（推荐）：原地反转 buf，buf[i] 与 buf[n - 1 - i] 互换。
// 只读写 buf 范围内的字节。
using ReverseBytesFn = void(MutableBytes buf);
void reverse_bytes_scalar(MutableBytes buf);
void reverse_bytes_avx512(MutableBytes buf);
void reverse_bytes_neon(MutableBytes buf);

inline std::vector<Impl<ReverseBytesFn>> reverse_bytes_impls() {
  std::vector<Impl<ReverseBytesFn>> v{{"scalar", reverse_bytes_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", reverse_bytes_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", reverse_bytes_neon});
#endif
  return v;
}

// transpose8x8_u16（实践）：8×8 uint16 原地转置，m[8 * r + c] 与 m[8 * c + r] 互换。
using Transpose8Fn = void(Matrix8 &m);
void transpose8x8_u16_scalar(Matrix8 &m);
void transpose8x8_u16_sse2(Matrix8 &m);
void transpose8x8_u16_neon(Matrix8 &m);

inline std::vector<Impl<Transpose8Fn>> transpose8x8_u16_impls() {
  std::vector<Impl<Transpose8Fn>> v{{"scalar", transpose8x8_u16_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"sse2", transpose8x8_u16_sse2});
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", transpose8x8_u16_neon});
#endif
  return v;
}
} // namespace simd::ch03
