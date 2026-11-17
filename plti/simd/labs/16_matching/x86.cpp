#if defined(__x86_64__)
#include "kernels.hpp"
#include <bit>
#include <cstring>
#include <immintrin.h>

namespace simd::ch16 {
__attribute__((target("avx512f,avx512bw"))) std::vector<std::size_t>
find_all_avx512(Bytes text, Bytes pattern) {
  const std::size_t n = text.size();
  const std::size_t m = pattern.size();
  if (m == 0 || m > n) {
    return find_all_scalar(text, pattern);
  }
  const std::size_t b = m - 1;
  const std::size_t starts = n - b; // 合法起点 0..n-m 的个数
  const std::uint8_t *t = text.data();
  const __m512i first = _mm512_set1_epi8(static_cast<char>(pattern[0]));
  const __m512i last = _mm512_set1_epi8(static_cast<char>(pattern[b]));
  std::vector<std::size_t> out;
  std::size_t candidates = 0;
  std::size_t i = 0;
  // 起点 i..i+63 都合法，当且仅当 i + 64 <= starts，即 i + b + 64 <= n。
  // 这个条件同时保证两次 load 都不越过 text 末尾。
  for (; starts - i >= 64; i += 64) {
    const __mmask64 eq0 = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(t + i), first);
    const __mmask64 eq1 = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(t + i + b), last);
    std::uint64_t cand = eq0 & eq1; // bit k 对应起点 i + k
    if (m <= 2) {
      // 两个位置覆盖了整个模式，候选就是匹配，不需要验证。
      const std::size_t k = out.size();
      out.resize(k + 64);
      out.resize(k + ch02::emit_positions(cand, i, out.data() + k));
      continue;
    }
    candidates += static_cast<std::size_t>(std::popcount(cand));
    while (cand != 0) {
      const std::size_t j = i + static_cast<std::size_t>(std::countr_zero(cand));
      // 首尾两个字节已经相等，只比较中间 m - 2 个字节。
      if (std::memcmp(t + j + 1, pattern.data() + 1, m - 2) == 0) {
        out.push_back(j);
      }
      cand &= cand - 1;
    }
    if (should_fallback(candidates, m, i + 64)) {
      // Shift-And 从 i + 64 重新开始，找出所有起点 >= i + 64 的匹配。
      shift_and_into(text.subspan(i + 64), pattern, i + 64, out);
      return out;
    }
  }
  // 剩余不足一块的起点 i..n-m 交给标量参考。
  find_all_scalar_into(text.subspan(i), pattern, i, out);
  return out;
}
} // namespace simd::ch16
#endif
