#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>
#include <bit>

namespace simd::ch05 {
// 8 个比较结果（0xFF / 0x00）与这些权重相与再横向相加，得到 8 位选择位图。
// 各权重是不同的 2 的幂，和不超过 255，vaddv_u8 不会回绕。
alignas(16) constexpr std::uint8_t bit_weights[16] = {1, 2, 4, 8, 16, 32, 64, 128,
                                                      1, 2, 4, 8, 16, 32, 64, 128};

std::size_t filter_bytes_neon(Bytes in, MutableBytes out, std::uint8_t threshold) {
  const std::size_t n = in.size();
  const uint8x16_t t = vdupq_n_u8(threshold);
  const uint8x16_t weights = vld1q_u8(bit_weights);
  std::size_t i = 0;
  std::size_t j = 0; // 不变量：j <= i
  for (; n - i >= 16; i += 16) {
    const uint8x16_t x = vld1q_u8(in.data() + i);
    const uint8x16_t bits = vandq_u8(vcgeq_u8(x, t), weights);
    const unsigned lo = vaddv_u8(vget_low_u8(bits));
    const unsigned hi = vaddv_u8(vget_high_u8(bits));
    // 低半：写入 [j, j + 8) ⊆ [0, i + 8)。
    const uint8x8_t lo_packed = vtbl1_u8(vget_low_u8(x), vld1_u8(compress_table[lo].data()));
    vst1_u8(out.data() + j, lo_packed);
    j += static_cast<std::size_t>(std::popcount(lo));
    // 高半接在低半的输出之后：此时 j <= i + 8，写入 [j, j + 8) ⊆ [0, i + 16)。
    const uint8x8_t hi_packed = vtbl1_u8(vget_high_u8(x), vld1_u8(compress_table[hi].data()));
    vst1_u8(out.data() + j, hi_packed);
    j += static_cast<std::size_t>(std::popcount(hi));
  }
  return filter_continue(in, out, i, j, threshold);
}
} // namespace simd::ch05
#endif
