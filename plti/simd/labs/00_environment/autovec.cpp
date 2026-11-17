#include "count_equal.hpp"
namespace simd::detail {
// 源码与 count_scalar 相同，但允许 -O3 自动向量化。本文件没有 ISA 选项，
// 编译器只能用基线指令（x86-64 为 SSE2，AArch64 为 NEON）。
std::size_t count_autovec(const std::uint8_t *p, std::size_t n, std::uint8_t value) {
  std::size_t count = 0;
  for (std::size_t i = 0; i < n; ++i) {
    count += p[i] == value;
  }
  return count;
}
} // namespace simd::detail
