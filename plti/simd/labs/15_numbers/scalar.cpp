#include "kernels.hpp"

namespace simd::ch15 {
std::uint32_t parse8_scalar(const unsigned char *p) {
  // 第一层：相邻两位，0..99。
  const std::uint32_t p0 = 10u * (p[0] - '0') + (p[1] - '0');
  const std::uint32_t p1 = 10u * (p[2] - '0') + (p[3] - '0');
  const std::uint32_t p2 = 10u * (p[4] - '0') + (p[5] - '0');
  const std::uint32_t p3 = 10u * (p[6] - '0') + (p[7] - '0');
  // 第二层：相邻两组，0..9999。第三层：0..99999999，仍在 uint32 内。
  const std::uint32_t q0 = 100u * p0 + p1;
  const std::uint32_t q1 = 100u * p2 + p3;
  return 10000u * q0 + q1;
}

std::uint64_t parse16_scalar(const unsigned char *p) {
  return std::uint64_t{parse8_scalar(p)} * 100000000u + parse8_scalar(p + 8);
}

std::optional<std::uint64_t> parse_u64_scalar(Bytes in) {
  if (in.empty()) {
    return std::nullopt;
  }
  std::uint64_t v = 0;
  for (const std::uint8_t c : in) {
    const unsigned d = static_cast<std::uint8_t>(c - '0'); // 非数字回绕到 >= 10
    if (d > 9) {
      return std::nullopt;
    }
    // 先检查再计算：10 * v + d <= MAX 当且仅当 v < MAX / 10，或 v == MAX / 10 且 d <= MAX % 10。
    if (v > kU64Max / 10 || (v == kU64Max / 10 && d > kU64Max % 10)) {
      return std::nullopt;
    }
    v = 10 * v + d;
  }
  return v;
}
} // namespace simd::ch15
