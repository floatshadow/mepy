#if defined(__x86_64__)
#include "kernels.hpp"
#include <bit>
#include <immintrin.h>

namespace simd::ch20 {
__attribute__((target("avx512f,avx512vl"))) std::size_t
intersect_block_avx512vl(Set a, Set b, std::span<std::uint32_t> out) {
  std::size_t i = 0;
  std::size_t j = 0;
  std::size_t k = 0;
  while (a.size() - i >= 4 && b.size() - j >= 4) {
    const __m128i va = _mm_loadu_si128(reinterpret_cast<const __m128i *>(a.data() + i));
    const __m128i vb = _mm_loadu_si128(reinterpret_cast<const __m128i *>(b.data() + j));
    // vb 轮转 0..3 个 lane：第 r 次比较让 a[l] 对上 b[(l + r) % 4]，四次覆盖全部 16 对。
    const __m128i rot1 = _mm_shuffle_epi32(vb, _MM_SHUFFLE(0, 3, 2, 1));
    const __m128i rot2 = _mm_shuffle_epi32(vb, _MM_SHUFFLE(1, 0, 3, 2));
    const __m128i rot3 = _mm_shuffle_epi32(vb, _MM_SHUFFLE(2, 1, 0, 3));
    const __m128i eq = _mm_or_si128(
        _mm_or_si128(_mm_cmpeq_epi32(va, vb), _mm_cmpeq_epi32(va, rot1)),
        _mm_or_si128(_mm_cmpeq_epi32(va, rot2), _mm_cmpeq_epi32(va, rot3)));
    // 每个 lane 的最高位组成 4 位 mask：bit l 为 1 表示 a[i + l] 出现在 b 的当前块中。
    const auto m = static_cast<unsigned>(_mm_movemask_ps(_mm_castsi128_ps(eq)));
    // 只写 popcount(m) 个元素，写入 [k, k + popcount(m))，不碰其后的位置。
    _mm_mask_compressstoreu_epi32(out.data() + k, static_cast<__mmask8>(m), va);
    k += static_cast<std::size_t>(std::popcount(m));
    // 最大值较小的一方已经处理完毕；相等时两方同时推进。
    const std::uint32_t amax = a[i + 3];
    const std::uint32_t bmax = b[j + 3];
    i += amax <= bmax ? 4 : 0;
    j += bmax <= amax ? 4 : 0;
  }
  return merge_continue(a, b, i, j, out, k);
}

__attribute__((target("avx512f,avx512vpopcntdq"))) std::uint64_t
bitset_and_count_avx512(std::span<const std::uint64_t> a, std::span<const std::uint64_t> b) {
  const std::size_t n = a.size();
  __m512i acc = _mm512_setzero_si512(); // 8 个 uint64 lane，每块每 lane 至多加 64
  std::size_t i = 0;
  for (; n - i >= 8; i += 8) {
    const __m512i x = _mm512_loadu_si512(a.data() + i);
    const __m512i y = _mm512_loadu_si512(b.data() + i);
    acc = _mm512_add_epi64(acc, _mm512_popcnt_epi64(_mm512_and_si512(x, y)));
  }
  return static_cast<std::uint64_t>(_mm512_reduce_add_epi64(acc)) +
         bitset_and_count_scalar(a.subspan(i), b.subspan(i));
}

__attribute__((target("avx512f"))) void sort8_columns_avx512(std::span<std::uint32_t> rows,
                                                             std::size_t width) {
  std::uint32_t *p = rows.data();
  std::size_t c = 0;
  for (; width - c >= 16; c += 16) {
    // 第 r 个向量是第 r 行的 16 个元素：每个 lane 是一列，16 列同时排序。
    __m512i v[8];
    for (std::size_t r = 0; r < 8; ++r) {
      v[r] = _mm512_loadu_si512(p + r * width + c);
    }
#pragma GCC unroll 19
    for (const auto [lo, hi] : sort8_network) {
      const __m512i x = _mm512_min_epu32(v[lo], v[hi]);
      v[hi] = _mm512_max_epu32(v[lo], v[hi]);
      v[lo] = x;
    }
    for (std::size_t r = 0; r < 8; ++r) {
      _mm512_storeu_si512(p + r * width + c, v[r]);
    }
  }
  sort8_columns_from(rows, width, c);
}
} // namespace simd::ch20
#endif
