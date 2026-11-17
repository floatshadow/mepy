#include "kernels.hpp"

namespace simd::ch09 {
std::size_t count_structural_scalar(Bytes in) {
  std::size_t count = 0;
  for (const std::uint8_t x : in) {
    count += ch04::is_structural_scalar(x);
  }
  return count;
}
} // namespace simd::ch09
