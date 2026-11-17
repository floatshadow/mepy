#if defined(__aarch64__)
#include "kernels.hpp"
#include "neon_mask.hpp"
#include <arm_neon.h>

namespace simd::ch02 {
std::size_t find_first_of_neon(Bytes input, Bytes needles) {
  const std::size_t n = input.size();
  if (needles.empty()) {
    return n;
  }
  const uint8x16_t c0 = vdupq_n_u8(padded_needle(needles, 0));
  const uint8x16_t c1 = vdupq_n_u8(padded_needle(needles, 1));
  const uint8x16_t c2 = vdupq_n_u8(padded_needle(needles, 2));
  const uint8x16_t c3 = vdupq_n_u8(padded_needle(needles, 3));
  std::size_t i = 0;
  for (; n - i >= 16; i += 16) {
    const uint8x16_t x = vld1q_u8(input.data() + i);
    // 每个 lane 是 0xFF（命中任一 needle）或 0x00，OR 保持这一形式。
    const uint8x16_t eq = vorrq_u8(vorrq_u8(vceqq_u8(x, c0), vceqq_u8(x, c1)),
                                   vorrq_u8(vceqq_u8(x, c2), vceqq_u8(x, c3)));
    // 先检查存在：横向最大值为 0 说明 16 个 lane 都没有命中。
    if (vmaxvq_u8(eq) == 0) {
      continue;
    }
    // 再提取：lane i 占 nibble_mask 的 bit 4i..4i+3，最低置位除以 4 就是 lane 号。
    return i + static_cast<std::size_t>(std::countr_zero(nibble_mask(eq))) / 4;
  }
  return i + find_first_of_scalar(input.subspan(i), needles);
}
} // namespace simd::ch02
#endif
