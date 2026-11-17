#if defined(__x86_64__)
#include "kernels.hpp"
#include <bit>
#include <immintrin.h>

namespace simd::ch04 {
__attribute__((target("avx512f,avx512bw"))) std::uint64_t
structural64_avx512(const std::uint8_t *p) {
  // vpshufb 只在每个 128 位子块内查表，所以把 16 项表复制到四个子块。
  const __m512i lo_table = _mm512_broadcast_i32x4(
      _mm_loadu_si128(reinterpret_cast<const __m128i *>(structural_tables.lo.data())));
  const __m512i hi_table = _mm512_broadcast_i32x4(
      _mm_loadu_si128(reinterpret_cast<const __m128i *>(structural_tables.hi.data())));
  const __m512i nibble = _mm512_set1_epi8(0x0F);
  const __m512i x = _mm512_loadu_si512(p);
  const __m512i lo = _mm512_and_si512(x, nibble);
  // 没有逐字节移位：16 位右移会把相邻字节的低 4 位移进本字节的高 4 位，AND 把它们清掉。
  const __m512i hi = _mm512_and_si512(_mm512_srli_epi16(x, 4), nibble);
  const __m512i lo_tags = _mm512_shuffle_epi8(lo_table, lo);
  const __m512i hi_tags = _mm512_shuffle_epi8(hi_table, hi);
  // vptestmb：(lo_tags & hi_tags) != 0 的 lane 置 1。
  return _mm512_test_epi8_mask(lo_tags, hi_tags);
}

__attribute__((target("avx512f,avx512bw"))) std::uint64_t
structural64_cmp_avx512(const std::uint8_t *p) {
  const __m512i x = _mm512_loadu_si512(p);
  const __mmask64 comma = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8(','));
  const __mmask64 colon = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8(':'));
  const __mmask64 lbracket = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('['));
  const __mmask64 rbracket = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8(']'));
  const __mmask64 lbrace = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('{'));
  const __mmask64 rbrace = _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('}'));
  return comma | colon | lbracket | rbracket | lbrace | rbrace;
}

__attribute__((target("avx512f,avx512bw"))) std::size_t count_structural_avx512(Bytes in) {
  const std::size_t n = in.size();
  std::size_t count = 0;
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    count += static_cast<std::size_t>(std::popcount(structural64_avx512(in.data() + i)));
  }
  return count + count_structural_scalar(in.subspan(i));
}

__attribute__((target("avx512f,avx512bw"))) std::uint64_t diagonal64_avx512(const std::uint8_t *p) {
  const __m512i nibble = _mm512_set1_epi8(0x0F);
  const __m512i x = _mm512_loadu_si512(p);
  const __m512i lo = _mm512_and_si512(x, nibble);
  const __m512i hi = _mm512_and_si512(_mm512_srli_epi16(x, 4), nibble);
  return _mm512_cmpeq_epi8_mask(lo, hi);
}
} // namespace simd::ch04
#endif
