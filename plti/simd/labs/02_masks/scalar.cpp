#include "kernels.hpp"

namespace simd::ch02 {
std::size_t find_first_of_scalar(Bytes input, Bytes needles) {
  for (std::size_t i = 0; i < input.size(); ++i) {
    for (const std::uint8_t c : needles) {
      if (input[i] == c) {
        return i;
      }
    }
  }
  return input.size();
}
} // namespace simd::ch02
