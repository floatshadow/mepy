#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>
#include <cstring>

namespace simd::ch22 {
std::size_t count_equal_tail_buffer_neon(const std::uint8_t *p, std::size_t n,
                                         std::uint8_t value) {
  const uint8x16_t needle = vdupq_n_u8(value);
  std::size_t count = 0, i = 0;
  for (; n - i >= 16; i += 16) {
    count += vaddvq_u8(vshrq_n_u8(vceqq_u8(vld1q_u8(p + i), needle), 7));
  }
  const std::size_t r = n - i; // 0..15
  if (r != 0) {
    std::uint8_t buf[16] = {};
    std::memcpy(buf, p + i, r);
    // valid 是向量形式的布尔值：lane j < r 时为 0xFF，其余为 0x00。
    const uint8x16_t lane = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
    const uint8x16_t valid = vcltq_u8(lane, vdupq_n_u8(static_cast<std::uint8_t>(r)));
    const uint8x16_t matched = vandq_u8(vceqq_u8(vld1q_u8(buf), needle), valid);
    count += vaddvq_u8(vshrq_n_u8(matched, 7));
  }
  return count;
}
} // namespace simd::ch22
#endif
