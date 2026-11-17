#if defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include "kernels.hpp"
#include <arm_neon.h>

namespace simd::ch17 {
Planes bitplanes64_neon(const std::uint8_t *p) {
  const uint8x16_t a = vld1q_u8(p);
  const uint8x16_t b = vld1q_u8(p + 16);
  const uint8x16_t c = vld1q_u8(p + 32);
  const uint8x16_t d = vld1q_u8(p + 48);
  Planes planes;
  for (unsigned k = 0; k < 8; ++k) {
    // vtstq_u8：(x[i] & (1 << k)) != 0 的 lane 置 0xFF。movemask64 把 4 个向量压成 64 位。
    const uint8x16_t bit = vdupq_n_u8(static_cast<std::uint8_t>(1u << k));
    planes[k] = ch02::movemask64(vtstq_u8(a, bit), vtstq_u8(b, bit), vtstq_u8(c, bit),
                                 vtstq_u8(d, bit));
  }
  return planes;
}
} // namespace simd::ch17
#endif
