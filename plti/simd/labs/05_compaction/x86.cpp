#if defined(__x86_64__)
#include "kernels.hpp"
#include <bit>
#include <immintrin.h>

namespace simd::ch05 {
__attribute__((target("avx512f,avx512bw,avx512vbmi2"))) std::size_t
filter_bytes_avx512(Bytes in, MutableBytes out, std::uint8_t threshold) {
  const std::size_t n = in.size();
  const __m512i t = _mm512_set1_epi8(static_cast<char>(threshold));
  std::size_t i = 0;
  std::size_t j = 0; // 不变量：j <= i
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(in.data() + i);
    const __mmask64 keep = _mm512_cmpge_epu8_mask(x, t);
    // 被选字节按原顺序移到低端，其余 lane 置零（zero-masking）。
    const __m512i packed = _mm512_maskz_compress_epi8(keep, x);
    // 写入 [j, j + 64) ⊆ [0, i + 64) ⊆ [0, n)：不越过 in.size()，原地时只覆盖已读入的字节。
    _mm512_storeu_si512(out.data() + j, packed);
    j += static_cast<std::size_t>(std::popcount(keep));
  }
  return filter_continue(in, out, i, j, threshold);
}
} // namespace simd::ch05
#endif
