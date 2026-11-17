#include "kernels.hpp"

namespace simd::ch04 {
std::uint64_t structural64_scalar(const std::uint8_t *p) {
  std::uint64_t m = 0;
  for (unsigned i = 0; i < 64; ++i) {
    m |= std::uint64_t{is_structural_scalar(p[i])} << i;
  }
  return m;
}

std::size_t count_structural_scalar(Bytes in) {
  std::size_t count = 0;
  for (const std::uint8_t x : in) {
    count += is_structural_scalar(x);
  }
  return count;
}

std::uint64_t diagonal64_scalar(const std::uint8_t *p) {
  std::uint64_t m = 0;
  for (unsigned i = 0; i < 64; ++i) {
    m |= std::uint64_t{is_diagonal_scalar(p[i])} << i;
  }
  return m;
}
} // namespace simd::ch04
