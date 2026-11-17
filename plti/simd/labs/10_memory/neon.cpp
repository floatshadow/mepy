#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>

namespace simd::ch10 {
std::uint64_t sum_u64_neon(std::span<const std::uint64_t> in) {
  const std::size_t n = in.size();
  const std::uint64_t *p = in.data();
  // 与 AVX-512 版本相同的结构：四个累加器，每轮读 64 字节。
  uint64x2_t a0 = vdupq_n_u64(0);
  uint64x2_t a1 = a0;
  uint64x2_t a2 = a0;
  uint64x2_t a3 = a0;
  std::size_t i = 0;
  for (; n - i >= 8; i += 8) {
    a0 = vaddq_u64(a0, vld1q_u64(p + i));
    a1 = vaddq_u64(a1, vld1q_u64(p + i + 2));
    a2 = vaddq_u64(a2, vld1q_u64(p + i + 4));
    a3 = vaddq_u64(a3, vld1q_u64(p + i + 6));
  }
  for (; n - i >= 2; i += 2) {
    a0 = vaddq_u64(a0, vld1q_u64(p + i));
  }
  const uint64x2_t acc = vaddq_u64(vaddq_u64(a0, a1), vaddq_u64(a2, a3));
  return vaddvq_u64(acc) + sum_u64_scalar(in.subspan(i));
}

void copy_neon(Bytes in, MutableBytes out) {
  const std::size_t n = in.size();
  std::size_t i = 0;
  for (; n - i >= 16; i += 16) {
    vst1q_u8(out.data() + i, vld1q_u8(in.data() + i));
  }
  copy_memcpy(in.subspan(i), out.subspan(i));
}
} // namespace simd::ch10
#endif
