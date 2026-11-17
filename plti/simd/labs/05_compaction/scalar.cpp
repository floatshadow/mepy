#include "kernels.hpp"

namespace simd::ch05 {
std::size_t filter_continue(Bytes in, MutableBytes out, std::size_t i, std::size_t j,
                            std::uint8_t threshold) {
  for (; i < in.size(); ++i) {
    // 先读 in[i] 再写 out[j]，且 j <= i，所以原地调用不会覆盖尚未读取的输入。
    const std::uint8_t x = in[i];
    if (x >= threshold) {
      out[j++] = x;
    }
  }
  return j;
}

std::size_t filter_bytes_scalar(Bytes in, MutableBytes out, std::uint8_t threshold) {
  return filter_continue(in, out, 0, 0, threshold);
}
} // namespace simd::ch05
