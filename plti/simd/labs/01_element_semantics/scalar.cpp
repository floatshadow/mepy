#include "kernels.hpp"

namespace simd::ch01 {
// 'A'..'Z' 平移后落在 0..25；小于 'A' 的字节在 uint8_t 上回绕到高值，同样不满足 <= 25。
bool is_upper(std::uint8_t x) { return static_cast<std::uint8_t>(x - 'A') <= 25; }

void lower_ascii_scalar(Bytes in, MutableBytes out) {
  for (std::size_t i = 0; i < in.size(); ++i) {
    const std::uint8_t x = in[i];
    out[i] = is_upper(x) ? static_cast<std::uint8_t>(x | 0x20) : x;
  }
}

std::uint64_t sum_bytes_scalar(Bytes in) {
  std::uint64_t sum = 0;
  for (const std::uint8_t x : in) {
    sum += x;
  }
  return sum;
}
} // namespace simd::ch01
