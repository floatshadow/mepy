#if defined(__x86_64__)
#include "kernels.hpp"
#include <immintrin.h>

namespace simd::ch15 {
__attribute__((target("ssse3"))) std::uint64_t parse16_ssse3(const unsigned char *p) {
  const __m128i d = _mm_sub_epi8(_mm_loadu_si128(reinterpret_cast<const __m128i *>(p)),
                                 _mm_set1_epi8('0'));
  // pmaddubsw：d 按无符号、系数按有符号相乘，相邻两积相加后饱和到 int16。最大 10*9 + 9 = 99。
  const __m128i p2 = _mm_maddubs_epi16(d, _mm_setr_epi8(10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1,
                                                        10, 1, 10, 1));
  // pmaddwd：int16 相乘，相邻两积相加为 int32。最大 100*99 + 99 = 9999。
  const __m128i p4 = _mm_madd_epi16(p2, _mm_setr_epi16(100, 1, 100, 1, 100, 1, 100, 1));
  // packssdw：int32 收窄为 int16，9999 <= 32767，不触发饱和。低 4 个 int16 是 q0..q3。
  const __m128i q = _mm_packs_epi32(p4, p4);
  // 再做一次 pmaddwd：最大 10000*9999 + 9999 = 99999999 < 2^31。
  const __m128i p8 = _mm_madd_epi16(q, _mm_setr_epi16(10000, 1, 10000, 1, 10000, 1, 10000, 1));
  // 低 64 位是两个 uint32：低半为前 8 位数字的值，高半为后 8 位数字的值。
  const std::uint64_t lo = static_cast<std::uint64_t>(_mm_cvtsi128_si64(p8));
  return (lo & 0xFFFFFFFFu) * 100000000u + (lo >> 32);
}
} // namespace simd::ch15
#endif
