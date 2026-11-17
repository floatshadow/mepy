#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>

namespace simd::ch06 {
std::uint32_t delta_decode_neon(std::span<const std::uint32_t> in, std::span<std::uint32_t> out,
                                std::uint32_t carry) {
  const std::size_t n = in.size();
  const uint32x4_t zero = vdupq_n_u32(0);
  uint32x4_t c = vdupq_n_u32(carry);
  std::size_t i = 0;
  for (; n - i >= 4; i += 4) {
    uint32x4_t x = vld1q_u32(in.data() + i);
    // vextq_u32(zero, x, 4 - k) 取拼接 zero:x 的 lane 4-k..7-k，即把 x 向高 lane 移 k 个。
    x = vaddq_u32(x, vextq_u32(zero, x, 3));
    x = vaddq_u32(x, vextq_u32(zero, x, 2));
    x = vaddq_u32(x, c);
    vst1q_u32(out.data() + i, x);
    c = vdupq_laneq_u32(x, 3); // 把 lane 3 广播到全部 lane
  }
  return delta_decode_scalar(in.subspan(i), out.subspan(i), vgetq_lane_u32(c, 0));
}
} // namespace simd::ch06
#endif
