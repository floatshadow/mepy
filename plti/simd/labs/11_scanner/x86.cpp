#if defined(__x86_64__)
#include "kernels.hpp"
#include <bit>
#include <immintrin.h>

namespace simd::ch11 {
__attribute__((target("avx512f,avx512bw"))) std::size_t skip_ident_avx512(Bytes input,
                                                                          std::size_t from) {
  const std::size_t n = input.size();
  const __m512i lo_table = _mm512_broadcast_i32x4(
      _mm_loadu_si128(reinterpret_cast<const __m128i *>(ident_tables.lo.data())));
  const __m512i hi_table = _mm512_broadcast_i32x4(
      _mm_loadu_si128(reinterpret_cast<const __m128i *>(ident_tables.hi.data())));
  const __m512i nibble = _mm512_set1_epi8(0x0F);
  std::size_t i = from;
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(input.data() + i);
    const __m512i lo = _mm512_and_si512(x, nibble);
    const __m512i hi = _mm512_and_si512(_mm512_srli_epi16(x, 4), nibble);
    // vptestnmb：行标签与列标签不相交的 lane 置 1，即不属于 [A-Za-z0-9_] 的字节。
    const std::uint64_t m = _cvtmask64_u64(_mm512_testn_epi8_mask(
        _mm512_shuffle_epi8(lo_table, lo), _mm512_shuffle_epi8(hi_table, hi)));
    if (m != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(m));
    }
  }
  return skip_ident_scalar(input, i);
}

__attribute__((target("avx512f,avx512bw"))) std::size_t skip_string_avx512(Bytes input,
                                                                           std::size_t from) {
  const std::size_t n = input.size();
  const __m512i quote = _mm512_set1_epi8('"');
  const __m512i backslash = _mm512_set1_epi8('\\');
  std::size_t i = from;
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(input.data() + i);
    const std::uint64_t m = _cvtmask64_u64(
        _kor_mask64(_mm512_cmpeq_epi8_mask(x, quote), _mm512_cmpeq_epi8_mask(x, backslash)));
    if (m != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(m));
    }
  }
  return skip_string_scalar(input, i);
}

__attribute__((target("avx512f,avx512bw"))) std::size_t skip_line_avx512(Bytes input,
                                                                         std::size_t from) {
  const std::size_t n = input.size();
  const __m512i lf = _mm512_set1_epi8('\n');
  std::size_t i = from;
  for (; n - i >= 64; i += 64) {
    const std::uint64_t m =
        _cvtmask64_u64(_mm512_cmpeq_epi8_mask(_mm512_loadu_si512(input.data() + i), lf));
    if (m != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(m));
    }
  }
  return skip_line_scalar(input, i);
}
} // namespace simd::ch11
#endif
