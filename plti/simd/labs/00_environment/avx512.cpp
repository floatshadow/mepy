#include "count_equal.hpp"
#include <bit>
#include <immintrin.h>
namespace simd::detail {
std::size_t count_avx512(const std::uint8_t *p, std::size_t n, std::uint8_t value) {
  const auto needle = _mm512_set1_epi8(std::bit_cast<char>(value));
  std::size_t count = 0, i = 0;
  for (; n - i >= 64; i += 64) {
    const auto bytes = _mm512_loadu_si512(p + i);
    // mask 的 bit j 为 1 表示 p[i + j] == value，popcount 即本块的匹配数。
    const auto mask = _mm512_cmpeq_epi8_mask(bytes, needle);
    count += std::popcount(static_cast<std::uint64_t>(mask));
  }
  // 源码按标量处理不足 64 字节的尾部。本文件带 -mavx512bw，GCC 可能把这个循环
  // 再自动向量化。第 22 章比较 masked load 等其他尾部方案。
  for (; i < n; ++i) {
    count += p[i] == value;
  }
  return count;
}
} // namespace simd::detail
