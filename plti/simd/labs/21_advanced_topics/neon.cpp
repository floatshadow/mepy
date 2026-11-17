#if defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include "kernels.hpp"
#include <algorithm>
#include <arm_neon.h>
#include <bit>

namespace simd::ch21 {
std::size_t common_prefix_neon(Bytes a, Bytes b) {
  const std::size_t n = std::min(a.size(), b.size());
  std::size_t i = 0;
  for (; n - i >= 16; i += 16) {
    const uint8x16_t eq = vceqq_u8(vld1q_u8(a.data() + i), vld1q_u8(b.data() + i));
    // nibble_mask 中每个相等的 lane 占 4 个 1，取反后每个不等的 lane 占 4 个 1。
    const std::uint64_t ne = ~ch02::nibble_mask(eq);
    if (ne != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(ne)) / 4;
    }
  }
  return i + common_prefix_scalar(a.subspan(i, n - i), b.subspan(i, n - i));
}
} // namespace simd::ch21
#endif
