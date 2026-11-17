#if defined(__x86_64__)
#include "kernels.hpp"
#include <immintrin.h>

namespace simd::ch17 {
__attribute__((target("avx512f,avx512bw"))) Planes bitplanes64_avx512(const std::uint8_t *p) {
  const __m512i x = _mm512_loadu_si512(p);
  Planes planes;
  for (unsigned k = 0; k < 8; ++k) {
    // vptestmb：(x[i] & (1 << k)) != 0 的 lane i 在 mask 中置 1，这个 mask 就是平面 k。
    const __m512i bit = _mm512_set1_epi8(static_cast<char>(1u << k));
    planes[k] = _cvtmask64_u64(_mm512_test_epi8_mask(x, bit));
  }
  return planes;
}

__attribute__((target("avx512f,avx512bw,avx512vbmi,gfni"))) Planes
bitplanes64_gfni(const std::uint8_t *p) {
  const __m512i x = _mm512_loadu_si512(p);
  // 每个 64 位 lane 内把 8 个字节倒序：r 的字节 m 是 x 的字节 7 - m。
  const __m512i reverse = _mm512_set_epi64(
      0x08090A0B0C0D0E0F, 0x0001020304050607, 0x08090A0B0C0D0E0F, 0x0001020304050607,
      0x08090A0B0C0D0E0F, 0x0001020304050607, 0x08090A0B0C0D0E0F, 0x0001020304050607);
  const __m512i r = _mm512_shuffle_epi8(x, reverse);
  // gf2p8affineqb 以 r 的每个 64 位 lane 为矩阵：结果字节 j 的 bit i 是
  // parity(r.byte[7 - i] & sel.byte[j])。sel.byte[j] = 1 << j，于是它等于 x.byte[i] 的 bit j。
  const __m512i sel = _mm512_set1_epi64(0x8040201008040201);
  const __m512i t = _mm512_gf2p8affine_epi64_epi8(sel, r, 0);
  // 此时 lane q 的字节 k 是平面 k 在位置 8q..8q+7 上的 8 位。vpermb 把它搬到字节 8k + q。
  const __m512i gather = _mm512_set_epi64(
      0x3F372F271F170F07, 0x3E362E261E160E06, 0x3D352D251D150D05, 0x3C342C241C140C04,
      0x3B332B231B130B03, 0x3A322A221A120A02, 0x3931292119110901, 0x3830282018100800);
  Planes planes;
  _mm512_storeu_si512(planes.data(), _mm512_permutexvar_epi8(gather, t));
  return planes;
}
} // namespace simd::ch17
#endif
