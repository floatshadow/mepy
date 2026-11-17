#if defined(__x86_64__)
#include "kernels.hpp"
#include <immintrin.h>

namespace simd::ch03 {
namespace {
// vpermb 的索引向量：位置 i 取源位置 63 - i。
constexpr Block64 kReverse64Index = [] {
  Block64 a{};
  for (std::size_t i = 0; i < 64; ++i) {
    a[i] = static_cast<std::uint8_t>(63 - i);
  }
  return a;
}();
} // namespace

__attribute__((target("avx512f,avx512bw"))) Block64 reverse64_avx512bw(const Block64 &in) {
  const __m512i x = _mm512_loadu_si512(in.data());
  // 同一张 16 字节反转表复制到四个子块：vpshufb 只能在子块内选字节。
  const __m512i rev16 = _mm512_broadcast_i32x4(
      _mm_setr_epi8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0));
  const __m512i local = _mm512_shuffle_epi8(x, rev16);
  // 立即数 0x1B = [3,2,1,0]：结果子块 k 取 local 的子块 3 - k。
  const __m512i whole = _mm512_shuffle_i64x2(local, local, _MM_SHUFFLE(0, 1, 2, 3));
  Block64 out;
  _mm512_storeu_si512(out.data(), whole);
  return out;
}

__attribute__((target("avx512f,avx512bw,avx512vbmi"))) Block64
reverse64_avx512vbmi(const Block64 &in) {
  const __m512i x = _mm512_loadu_si512(in.data());
  const __m512i index = _mm512_loadu_si512(kReverse64Index.data());
  Block64 out;
  _mm512_storeu_si512(out.data(), _mm512_permutexvar_epi8(index, x)); // 注意参数顺序：索引在前
  return out;
}

__attribute__((target("avx512f,avx512bw"))) Block64 pshufb_avx512bw(const Block64 &table,
                                                                    const Block64 &index) {
  const __m512i t = _mm512_loadu_si512(table.data());
  const __m512i i = _mm512_loadu_si512(index.data());
  Block64 out;
  _mm512_storeu_si512(out.data(), _mm512_shuffle_epi8(t, i));
  return out;
}

__attribute__((target("avx512f,avx512bw,avx512vbmi"))) Block64
vpermb_avx512vbmi(const Block64 &table, const Block64 &index) {
  const __m512i t = _mm512_loadu_si512(table.data());
  const __m512i i = _mm512_loadu_si512(index.data());
  Block64 out;
  _mm512_storeu_si512(out.data(), _mm512_permutexvar_epi8(i, t));
  return out;
}

__attribute__((target("sse2"))) void transpose4x4_sse2(Matrix4 &m) {
  auto *p = reinterpret_cast<__m128i *>(m.data());
  const __m128i r0 = _mm_loadu_si128(p + 0); // [a0 b0 c0 d0]
  const __m128i r1 = _mm_loadu_si128(p + 1); // [a1 b1 c1 d1]
  const __m128i r2 = _mm_loadu_si128(p + 2);
  const __m128i r3 = _mm_loadu_si128(p + 3);
  // 第一层：32 位交错，把两行配成 (行, 列) 对。
  const __m128i t0 = _mm_unpacklo_epi32(r0, r1); // [a0 a1 b0 b1]
  const __m128i t1 = _mm_unpacklo_epi32(r2, r3); // [a2 a3 b2 b3]
  const __m128i t2 = _mm_unpackhi_epi32(r0, r1); // [c0 c1 d0 d1]
  const __m128i t3 = _mm_unpackhi_epi32(r2, r3); // [c2 c3 d2 d3]
  // 第二层：64 位交错，把两对拼成一整列。
  _mm_storeu_si128(p + 0, _mm_unpacklo_epi64(t0, t1)); // [a0 a1 a2 a3]
  _mm_storeu_si128(p + 1, _mm_unpackhi_epi64(t0, t1)); // [b0 b1 b2 b3]
  _mm_storeu_si128(p + 2, _mm_unpacklo_epi64(t2, t3)); // [c0 c1 c2 c3]
  _mm_storeu_si128(p + 3, _mm_unpackhi_epi64(t2, t3)); // [d0 d1 d2 d3]
}
} // namespace simd::ch03
#endif
