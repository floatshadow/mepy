#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>

namespace simd::ch15 {
namespace {
// 每层的系数对 (B, 1)：高位数字所在的低编号元素乘 B。
constexpr std::uint8_t k10[16] = {10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1};
constexpr std::uint16_t k100[8] = {100, 1, 100, 1, 100, 1, 100, 1};
constexpr std::uint32_t k10000[4] = {10000, 1, 10000, 1};
} // namespace

std::uint64_t parse16_neon(const unsigned char *p) {
  const uint8x16_t d = vsubq_u8(vld1q_u8(p), vdupq_n_u8('0'));
  // 每层先做同宽乘法（积不超过元素宽度），再用 vpaddlq 把相邻两元素相加并拓宽一倍。
  const uint16x8_t p2 = vpaddlq_u8(vmulq_u8(d, vld1q_u8(k10)));         // 10*d + d'，0..99
  const uint32x4_t p4 = vpaddlq_u16(vmulq_u16(p2, vld1q_u16(k100)));    // 0..9999
  const uint64x2_t p8 = vpaddlq_u32(vmulq_u32(p4, vld1q_u32(k10000))); // 0..99999999
  return vgetq_lane_u64(p8, 0) * 100000000u + vgetq_lane_u64(p8, 1);
}
} // namespace simd::ch15
#endif
