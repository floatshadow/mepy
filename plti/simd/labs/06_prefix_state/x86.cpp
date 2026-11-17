#if defined(__x86_64__)
#include "kernels.hpp"
#include <immintrin.h>

namespace simd::ch06 {
__attribute__((target("avx512f"))) std::uint32_t
delta_decode_avx512(std::span<const std::uint32_t> in, std::span<std::uint32_t> out,
                    std::uint32_t carry) {
  const std::size_t n = in.size();
  const __m512i zero = _mm512_setzero_si512();
  const __m512i last = _mm512_set1_epi32(15);
  __m512i c = _mm512_set1_epi32(static_cast<int>(carry)); // 16 个 lane 都是 carry
  std::size_t i = 0;
  for (; n - i >= 16; i += 16) {
    __m512i x = _mm512_loadu_si512(in.data() + i);
    // alignr(x, zero, 16 - k) 取拼接 x:zero 的 lane 16-k..31-k，即把 x 向高 lane 移 k 个，
    // 低 k 个 lane 补加法单位元 0。四步之后 lane j 是 in[i]..in[i + j] 之和。
    x = _mm512_add_epi32(x, _mm512_alignr_epi32(x, zero, 15));
    x = _mm512_add_epi32(x, _mm512_alignr_epi32(x, zero, 14));
    x = _mm512_add_epi32(x, _mm512_alignr_epi32(x, zero, 12));
    x = _mm512_add_epi32(x, _mm512_alignr_epi32(x, zero, 8));
    // 块内 scan 不依赖 c，跨块的循环携带依赖只有下面的加法与广播。
    x = _mm512_add_epi32(x, c);
    _mm512_storeu_si512(out.data() + i, x);
    c = _mm512_permutexvar_epi32(last, x); // 把 lane 15 广播到全部 lane
  }
  carry = static_cast<std::uint32_t>(_mm_cvtsi128_si32(_mm512_castsi512_si128(c)));
  return delta_decode_scalar(in.subspan(i), out.subspan(i), carry);
}

__attribute__((target("pclmul,sse2"))) std::uint64_t prefix_xor_clmul(std::uint64_t q) {
  const __m128i a = _mm_set_epi64x(0, static_cast<long long>(q));
  const __m128i ones = _mm_set1_epi8(-1);
  // 立即数 0 选两个操作数的低 64 位相乘。乘积的 bit i (i < 64) 是 q 的 bit 0..i 的 XOR。
  const __m128i product = _mm_clmulepi64_si128(a, ones, 0);
  return static_cast<std::uint64_t>(_mm_cvtsi128_si64(product));
}
} // namespace simd::ch06
#endif
