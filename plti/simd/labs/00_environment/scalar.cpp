#include "count_equal.hpp"
namespace simd::detail {
// 关闭自动向量化的标量基线：CMakeLists.txt 只给本文件加 -fno-tree-vectorize
// （Clang 为 -fno-vectorize），其余 -O3 优化照常。
std::size_t count_scalar(const std::uint8_t *p, std::size_t n, std::uint8_t value) {
  std::size_t count = 0;
  for (std::size_t i = 0; i < n; ++i) {
    count += p[i] == value;
  }
  return count;
}
} // namespace simd::detail
