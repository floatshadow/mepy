#if defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include "kernels.hpp"
#include <arm_neon.h>

namespace simd::ch19 {
std::uint16_t candidates_neon(const std::uint8_t *control, std::uint8_t tag) {
  const uint8x16_t g = vld1q_u8(control);
  // vceqq_u8 给出 0xFF / 0x00 向量，movemask16 把它压成与 x86 相同的 16 位位图。
  return ch02::movemask16(vceqq_u8(g, vdupq_n_u8(tag)));
}

std::uint16_t match_empty_neon(const std::uint8_t *control) {
  const uint8x16_t g = vld1q_u8(control);
  return ch02::movemask16(vceqq_u8(g, vdupq_n_u8(kEmpty)));
}
} // namespace simd::ch19
#endif
