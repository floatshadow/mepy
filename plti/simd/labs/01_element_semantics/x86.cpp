#if defined(__x86_64__)
#include "kernels.hpp"
#include <immintrin.h>

namespace simd::ch01 {
__attribute__((target("avx512f,avx512bw"))) void lower_ascii_avx512(Bytes in, MutableBytes out) {
  const std::size_t n = in.size();
  const __m512i first = _mm512_set1_epi8('A');
  const __m512i span = _mm512_set1_epi8(25);
  const __m512i bit = _mm512_set1_epi8(0x20);
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(in.data() + i);
    // 无符号比较：(x - 'A') <= 25 的 lane 在 mask 中置 1。
    const __mmask64 upper = _mm512_cmple_epu8_mask(_mm512_sub_epi8(x, first), span);
    // merge-masking：upper 为 1 的 lane 取 x + 0x20，其余 lane 保留 x。
    const __m512i y = _mm512_mask_add_epi8(x, upper, x, bit);
    _mm512_storeu_si512(out.data() + i, y);
  }
  lower_ascii_scalar(in.subspan(i), out.subspan(i));
}

__attribute__((target("avx512f,avx512bw"))) std::uint64_t sum_bytes_avx512(Bytes in) {
  const std::size_t n = in.size();
  const __m512i zero = _mm512_setzero_si512();
  __m512i acc = zero; // 8 个 uint64 lane
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(in.data() + i);
    // SAD 对每组 8 个字节求 |x - 0| 之和，结果放在对应的 64-bit lane，上界 8*255。
    acc = _mm512_add_epi64(acc, _mm512_sad_epu8(x, zero));
  }
  return static_cast<std::uint64_t>(_mm512_reduce_add_epi64(acc)) +
         sum_bytes_scalar(in.subspan(i));
}
} // namespace simd::ch01
#endif
