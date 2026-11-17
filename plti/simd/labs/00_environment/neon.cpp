#include "count_equal.hpp"
#include <arm_neon.h>
namespace simd::detail {
std::size_t count_neon(const std::uint8_t *p, std::size_t n, std::uint8_t value) {
  const auto needle = vdupq_n_u8(value);
  std::size_t count = 0, i = 0;
  for (; n - i >= 16; i += 16) {
    const auto matched = vceqq_u8(vld1q_u8(p + i), needle);
    // 比较产生 0xff / 0；转成 1 / 0 后求和，上界为 16。
    count += vaddvq_u8(vshrq_n_u8(matched, 7));
  }
  for (; i < n; ++i) {
    count += p[i] == value;
  }
  return count;
}
} // namespace simd::detail
