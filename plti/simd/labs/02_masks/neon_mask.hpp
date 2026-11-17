#pragma once
// NEON 的比较结果是逐 lane 的 0xFF / 0x00 向量。本文件把它转成标量位图，
// 供后续各章复用。x86 的 AVX-512 比较直接产生 __mmask64，不需要这些函数。
// 三个函数的输入都必须是每个字节全 0 或全 1 的向量，推导以小端 AArch64 为前提。
#if defined(__aarch64__)
#include <arm_neon.h>
#include <cstdint>

namespace simd::ch02 {
// 每个输入 lane 在结果中占 4 个相同的位：lane i 对应 bit 4i..4i+3。
// 首个命中位置 = countr_zero(m) / 4；m 为 0 时该式得 16，即 lane 数。
// 小端下 16 位 lane j 的低字节是 eq[2j]、高字节是 eq[2j+1]。右移 4 位再收窄保留原
// bit 4..11，即 eq[2j] 的高 nibble 与 eq[2j+1] 的低 nibble。
inline std::uint64_t nibble_mask(uint8x16_t eq) {
  const uint8x8_t narrowed = vshrn_n_u16(vreinterpretq_u16_u8(eq), 4);
  return vget_lane_u64(vreinterpret_u64_u8(narrowed), 0);
}

// 紧凑位图：bit i 对应 lane i。
// 每半 8 个 lane 的权重是互不相同的 2 的幂，相加不产生进位，所以 vaddv 的和等于按位或。
inline std::uint16_t movemask16(uint8x16_t eq) {
  const uint8x16_t weights = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};
  const uint8x16_t t = vandq_u8(eq, weights);
  return static_cast<std::uint16_t>(vaddv_u8(vget_low_u8(t)) |
                                    (vaddv_u8(vget_high_u8(t)) << 8));
}

// 四个向量（共 64 个 lane）合成一个 64 位紧凑位图：bit 16k+i 对应第 k 个向量的 lane i。
// 每层 vpaddq 把相邻两个字节相加，两者的置位互不重叠，加法因此等于按位或。
// 三层之后第 k 个向量的 lane 0..7 落在字节 2k，lane 8..15 落在字节 2k+1。
inline std::uint64_t movemask64(uint8x16_t a, uint8x16_t b, uint8x16_t c, uint8x16_t d) {
  const uint8x16_t weights = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};
  uint8x16_t ab = vpaddq_u8(vandq_u8(a, weights), vandq_u8(b, weights));
  const uint8x16_t cd = vpaddq_u8(vandq_u8(c, weights), vandq_u8(d, weights));
  ab = vpaddq_u8(ab, cd);
  ab = vpaddq_u8(ab, ab);
  return vgetq_lane_u64(vreinterpretq_u64_u8(ab), 0);
}
} // namespace simd::ch02
#endif
