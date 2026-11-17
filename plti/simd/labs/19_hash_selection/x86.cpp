#if defined(__x86_64__)
#include "kernels.hpp"
#include <bit>
#include <immintrin.h>

namespace simd::ch19 {
__attribute__((target("sse2"))) std::uint16_t candidates_sse2(const std::uint8_t *control,
                                                              std::uint8_t tag) {
  const __m128i g = _mm_loadu_si128(reinterpret_cast<const __m128i *>(control));
  const __m128i eq = _mm_cmpeq_epi8(g, _mm_set1_epi8(static_cast<char>(tag)));
  // eq 的每个字节是 0xFF 或 0x00，movemask 取每个字节的最高位，bit i 对应字节 i。
  return static_cast<std::uint16_t>(_mm_movemask_epi8(eq));
}

__attribute__((target("sse2"))) std::uint16_t match_empty_sse2(const std::uint8_t *control) {
  const __m128i g = _mm_loadu_si128(reinterpret_cast<const __m128i *>(control));
  const __m128i eq = _mm_cmpeq_epi8(g, _mm_set1_epi8(static_cast<char>(kEmpty)));
  return static_cast<std::uint16_t>(_mm_movemask_epi8(eq));
}

__attribute__((target("avx512f,avx512bw,avx512vl"))) std::uint16_t
candidates_avx512vl(const std::uint8_t *control, std::uint8_t tag) {
  const __m128i g = _mm_loadu_si128(reinterpret_cast<const __m128i *>(control));
  // VL 让 BW 的字节比较作用在 128 位寄存器上，结果直接写进 mask 寄存器。
  return _mm_cmpeq_epi8_mask(g, _mm_set1_epi8(static_cast<char>(tag)));
}

__attribute__((target("avx512f,avx512bw,avx512vl"))) std::uint16_t
match_empty_avx512vl(const std::uint8_t *control) {
  const __m128i g = _mm_loadu_si128(reinterpret_cast<const __m128i *>(control));
  return _mm_cmpeq_epi8_mask(g, _mm_set1_epi8(static_cast<char>(kEmpty)));
}

__attribute__((target("avx512f"))) Selection
select_lt_avx512(std::span<const std::int32_t> column, std::int32_t bound, Representation rep) {
  const std::size_t n = column.size();
  const std::int32_t *p = column.data();
  const __m512i b = _mm512_set1_epi32(bound);
  Selection out;
  std::size_t i = 0;
  if (rep == Representation::bitmap) {
    out.bitmap.assign((n + 63) / 64, 0);
    for (; n - i >= 16; i += 16) {
      const __mmask16 m = _mm512_cmplt_epi32_mask(_mm512_loadu_si512(p + i), b);
      // i 是 16 的倍数，16 位 mask 整段落在同一个 64 位字中。
      out.bitmap[i / 64] |= std::uint64_t{_cvtmask16_u32(m)} << (i % 64);
    }
  } else {
    const bool indices = rep == Representation::indices;
    // 两种表示都是 32 位元素，共用同一段输出循环。
    std::int32_t *dst = nullptr;
    if (indices) {
      out.indices.resize(n);
      dst = reinterpret_cast<std::int32_t *>(out.indices.data());
    } else {
      out.values.resize(n);
      dst = out.values.data();
    }
    __m512i rowid = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    const __m512i step = _mm512_set1_epi32(16);
    std::size_t k = 0;
    for (; n - i >= 16; i += 16) {
      const __m512i x = _mm512_loadu_si512(p + i);
      const __mmask16 m = _mm512_cmplt_epi32_mask(x, b);
      // 只写 popcount(m) 个元素，k <= i，写入范围在 [0, n) 内。
      _mm512_mask_compressstoreu_epi32(dst + k, m, indices ? rowid : x);
      k += static_cast<std::size_t>(std::popcount(_cvtmask16_u32(m)));
      rowid = _mm512_add_epi32(rowid, step);
    }
    out.indices.resize(indices ? k : 0);
    out.values.resize(indices ? 0 : k);
  }
  select_lt_from(column, bound, rep, i, out);
  return out;
}
} // namespace simd::ch19
#endif
