#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>

namespace simd::ch01 {
void lower_ascii_neon(Bytes in, MutableBytes out) {
  const std::size_t n = in.size();
  const uint8x16_t first = vdupq_n_u8('A');
  const uint8x16_t span = vdupq_n_u8(25);
  const uint8x16_t bit = vdupq_n_u8(0x20);
  std::size_t i = 0;
  for (; n - i >= 16; i += 16) {
    const uint8x16_t x = vld1q_u8(in.data() + i);
    // 比较结果是逐元素的 0xFF / 0x00，可直接当作位选择的 mask。
    const uint8x16_t upper = vcleq_u8(vsubq_u8(x, first), span);
    vst1q_u8(out.data() + i, vorrq_u8(x, vandq_u8(upper, bit)));
  }
  lower_ascii_scalar(in.subspan(i), out.subspan(i));
}

std::uint64_t sum_bytes_neon(Bytes in) {
  const std::size_t n = in.size();
  uint64x2_t total = vdupq_n_u64(0);
  std::size_t i = 0;
  while (n - i >= 16) {
    // 每块让每个 uint16 lane 增加两个字节之和，至多 510。
    // 65535 / 510 ≈ 128.5，所以连续累加 128 块后必须把 uint16 lane 倒进更宽的累加器。
    uint16x8_t acc = vdupq_n_u16(0);
    for (int block = 0; block < 128 && n - i >= 16; ++block, i += 16) {
      acc = vpadalq_u8(acc, vld1q_u8(in.data() + i));
    }
    total = vpadalq_u32(total, vpaddlq_u16(acc));
  }
  return vaddvq_u64(total) + sum_bytes_scalar(in.subspan(i));
}
} // namespace simd::ch01
#endif
