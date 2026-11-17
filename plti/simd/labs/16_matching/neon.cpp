#if defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include "kernels.hpp"
#include <arm_neon.h>
#include <bit>
#include <cstring>

namespace simd::ch16 {
std::vector<std::size_t> find_all_neon(Bytes text, Bytes pattern) {
  const std::size_t n = text.size();
  const std::size_t m = pattern.size();
  if (m == 0 || m > n) {
    return find_all_scalar(text, pattern);
  }
  const std::size_t b = m - 1;
  const std::size_t starts = n - b; // 合法起点 0..n-m 的个数
  const std::uint8_t *t = text.data();
  const uint8x16_t first = vdupq_n_u8(pattern[0]);
  const uint8x16_t last = vdupq_n_u8(pattern[b]);
  std::vector<std::size_t> out;
  std::size_t candidates = 0;
  std::size_t i = 0;
  // 与 AVX-512 版相同的块条件，块宽 16：i + b + 16 <= n。
  for (; starts - i >= 16; i += 16) {
    const uint8x16_t eq =
        vandq_u8(vceqq_u8(vld1q_u8(t + i), first), vceqq_u8(vld1q_u8(t + i + b), last));
    // nibble_mask 给每个 lane 4 个相同的位。只留每个 nibble 的最低位，
    // 之后每轮清一位恰好对应一个 lane，lane 号是位下标除以 4。
    std::uint64_t cand = ch02::nibble_mask(eq) & 0x1111111111111111;
    if (m > 2) {
      candidates += static_cast<std::size_t>(std::popcount(cand));
    }
    while (cand != 0) {
      const std::size_t j = i + static_cast<std::size_t>(std::countr_zero(cand)) / 4;
      // m <= 2 时两个位置覆盖了整个模式，候选就是匹配。
      if (m <= 2 || std::memcmp(t + j + 1, pattern.data() + 1, m - 2) == 0) {
        out.push_back(j);
      }
      cand &= cand - 1;
    }
    if (should_fallback(candidates, m, i + 16)) {
      shift_and_into(text.subspan(i + 16), pattern, i + 16, out);
      return out;
    }
  }
  find_all_scalar_into(text.subspan(i), pattern, i, out);
  return out;
}
} // namespace simd::ch16
#endif
