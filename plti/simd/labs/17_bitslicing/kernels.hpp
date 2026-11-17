#pragma once
// 第 17 章：位平面与 bitslicing。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <bit>
#include <cstdint>
#include <span>
#include <vector>

namespace simd::ch17 {
// 本章把 8 个字节读成一个 uint64，并假定字节 i 落在 bit 8i..8i+7。
static_assert(std::endian::native == std::endian::little, "本章的位置约定以小端为前提");

// ---- 8x8 比特矩阵转置 ----
// 输入字节 i 是矩阵的第 i 行，它的 bit k 是第 k 列。输出 out[k] 的 bit i 等于 in[i] 的 bit k。
// 位置约定：位平面的 bit i（最低位为 bit 0）对应最低地址起第 i 个输入字节。
using Byte8 = std::array<std::uint8_t, 8>;
using Transpose8Fn = Byte8(Byte8 in);
Byte8 transpose8x8_scalar(Byte8 in); // 双循环，逐位搬运
Byte8 transpose8x8_swar(Byte8 in);   // 三步 delta-swap

inline std::vector<Impl<Transpose8Fn>> transpose8x8_impls() {
  return {{"scalar", transpose8x8_scalar}, {"swar", transpose8x8_swar}};
}

// ---- 64 字节块的位平面 ----
// planes[k] 的 bit i 等于 p[i] 的 bit k。读 p[0..63]，调用者保证 64 个字节可读。
using Planes = std::array<std::uint64_t, 8>;
using PlanesFn = Planes(const std::uint8_t *p);
Planes bitplanes64_scalar(const std::uint8_t *p);
Planes bitplanes64_swar(const std::uint8_t *p);   // 8 次 transpose8x8_swar 再拼字节
Planes bitplanes64_avx512(const std::uint8_t *p); // 8 次 vptestmb
Planes bitplanes64_gfni(const std::uint8_t *p);   // vpshufb + gf2p8affineqb + vpermb
Planes bitplanes64_neon(const std::uint8_t *p);   // 每个平面 4 次 vtst + movemask64

inline std::vector<Impl<PlanesFn>> bitplanes64_impls() {
  std::vector<Impl<PlanesFn>> v{{"scalar", bitplanes64_scalar}, {"swar", bitplanes64_swar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", bitplanes64_avx512});
  }
  if (cpu::gfni() && cpu::avx512vbmi()) {
    v.push_back({"gfni", bitplanes64_gfni});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", bitplanes64_neon});
#endif
  return v;
}

// 逆转换：out[i] 的 bit k 等于 planes[k] 的 bit i。写 out[0..63]。
using FromPlanesFn = void(const Planes &planes, std::uint8_t *out);
void from_bitplanes64_scalar(const Planes &planes, std::uint8_t *out);

// ---- 尾部 ----
// 低 n 位为 1 的 mask，n 属于 0..64。n == 64 时 1 << 64 是未定义行为，单独处理。
constexpr std::uint64_t valid_mask(std::size_t n) {
  return n >= 64 ? ~std::uint64_t{0} : (std::uint64_t{1} << n) - 1;
}

// 读 p[0..n-1]（n 属于 0..64）并转成位平面。n < 64 时先复制进填零的 64 字节缓冲区，
// 所以位置 n..63 在每个平面中都是 0。不越过 p[n-1] 读。
Planes load_planes(const std::uint8_t *p, std::size_t n, PlanesFn *to_planes);

// ---- 位平面上的谓词 ----
// 返回位图：bit i 为 1 当且仅当位置 i 的字节等于 c。不与任何 valid mask 相与。
std::uint64_t eq_const_planes(const Planes &b, std::uint8_t c);
// '0'..'9'（0x30..0x39）的位图。不与任何 valid mask 相与。
std::uint64_t is_digit_planes(const Planes &b);

// 三个类别共享中间项，一次算出。
struct Classes {
  std::uint64_t digit; // '0'..'9'
  std::uint64_t upper; // 'A'..'Z'
  std::uint64_t lower; // 'a'..'z'
};
Classes ascii_classes_planes(const Planes &b);

// out[j / 64] 的 bit j % 64 为 1 当且仅当 in[j] == c。要求 out.size() >= (in.size() + 63) / 64。
// 每块都经过位平面，最后一块的结果与 valid_mask 相与，out 中超出 in.size() 的位为 0。
void eq_const_bitmap(Bytes in, std::uint8_t c, std::span<std::uint64_t> out, PlanesFn *to_planes);

// ---- 练习 ----
// transpose_inverse（推荐）：transpose8x8_swar 的逆，以及 from_bitplanes64 的原生版本。
Byte8 transpose8x8_inverse_swar(Byte8 in);
void from_bitplanes64_avx512(const Planes &planes, std::uint8_t *out);
void from_bitplanes64_neon(const Planes &planes, std::uint8_t *out);

inline std::vector<Impl<FromPlanesFn>> from_bitplanes64_impls() {
  std::vector<Impl<FromPlanesFn>> v{{"scalar", from_bitplanes64_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", from_bitplanes64_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", from_bitplanes64_neon});
#endif
  return v;
}

// planes_shift_and（实践）：两字符模式 first second。in 是调用者分段喂入的一个 chunk。
// out[j / 64] 的 bit j % 64 为 1 当且仅当 in[j] == second，且它前一个字节（可能在上一个
// chunk 中）等于 first。carry 表示上一个 chunk 的最后一个字节等于 first，第一个 chunk 传 false。
// 返回本 chunk 结束时的 carry，空 chunk 原样返回 carry。要求 out.size() >= (in.size() + 63) / 64，
// out 中超出 in.size() 的位为 0。
bool pair_match_chunk(Bytes in, std::uint8_t first, std::uint8_t second,
                      std::span<std::uint64_t> out, bool carry);
} // namespace simd::ch17
