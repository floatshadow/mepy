#if defined(__x86_64__)
#include "kernels.hpp"
#include <bit>
#include <immintrin.h>

namespace simd::ch07 {
__attribute__((target("avx512f"))) std::size_t select_soa_avx512(const Columns &cols,
                                                                 std::uint32_t t,
                                                                 std::uint32_t threshold,
                                                                 std::span<std::uint32_t> out) {
  const std::size_t n = cols.tags.size();
  const __m512i tv = _mm512_set1_epi32(static_cast<int>(t));
  const __m512i thv = _mm512_set1_epi32(static_cast<int>(threshold));
  const __m512i step = _mm512_set1_epi32(16);
  // 第 j 个 lane 存行号 i + j。
  __m512i rowid = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
  std::size_t i = 0, k = 0;
  for (; n - i >= 16; i += 16) {
    const __m512i tags = _mm512_loadu_si512(cols.tags.data() + i);
    const __m512i values = _mm512_loadu_si512(cols.values.data() + i);
    // 第二次比较以第一次的结果为 mask，只在 tag 命中的 lane 上比较，结果即两者之与。
    const __mmask16 hit =
        _mm512_mask_cmpge_epu32_mask(_mm512_cmpeq_epi32_mask(tags, tv), values, thv);
    // compress 只写 popcount(hit) 个元素，按 lane 顺序排列，行号因此递增。
    _mm512_mask_compressstoreu_epi32(out.data() + k, hit, rowid);
    k += static_cast<std::size_t>(std::popcount(static_cast<unsigned>(hit)));
    rowid = _mm512_add_epi32(rowid, step);
  }
  return k + select_soa_from(cols, i, t, threshold, out.data() + k);
}

__attribute__((target("avx512f"))) std::size_t select_aos_avx512(std::span<const Record> rows,
                                                                 std::uint32_t t,
                                                                 std::uint32_t threshold,
                                                                 std::span<std::uint32_t> out) {
  const std::size_t n = rows.size();
  const __m512i tv = _mm512_set1_epi32(static_cast<int>(t));
  const __m512i thv = _mm512_set1_epi32(static_cast<int>(threshold));
  const __m512i step = _mm512_set1_epi32(8);
  // 8 条记录占 16 个 lane：lane 2j 是第 j 条的 tag，lane 2j+1 是它的 value。
  // 行号向量让 lane 2j 与 2j+1 都存 i + j，compress 时只会选中偶数 lane。
  __m512i rowid = _mm512_setr_epi32(0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7);
  std::size_t i = 0, k = 0;
  for (; n - i >= 8; i += 8) {
    const __m512i x = _mm512_loadu_si512(rows.data() + i);
    const unsigned tag_mask = _mm512_cmpeq_epi32_mask(x, tv);    // 只有偶数位有意义
    const unsigned value_mask = _mm512_cmpge_epu32_mask(x, thv); // 只有奇数位有意义
    // value 的结果右移一位对齐到同一记录的 tag 位，0x5555 丢掉奇数位上的无关比较。
    const auto hit = static_cast<__mmask16>(tag_mask & (value_mask >> 1) & 0x5555u);
    _mm512_mask_compressstoreu_epi32(out.data() + k, hit, rowid);
    k += static_cast<std::size_t>(std::popcount(static_cast<unsigned>(hit)));
    rowid = _mm512_add_epi32(rowid, step);
  }
  return k + select_aos_from(rows, i, t, threshold, out.data() + k);
}

__attribute__((target("avx512f"))) void
histogram_gather_scatter_avx512(std::span<const std::uint32_t> idx,
                                std::span<std::uint32_t> counts) {
  const std::size_t n = idx.size();
  const __m512i one = _mm512_set1_epi32(1);
  std::size_t j = 0;
  for (; n - j >= 16; j += 16) {
    const __m512i where = _mm512_loadu_si512(idx.data() + j);
    // 16 个 lane 各自读旧值、加一、写回。同一块内两个 lane 的索引相同时，
    // 它们读到同一个旧值，写回同一个新值，其中一次更新丢失。
    const __m512i old = _mm512_i32gather_epi32(where, counts.data(), 4);
    _mm512_i32scatter_epi32(counts.data(), where, _mm512_add_epi32(old, one), 4);
  }
  histogram_scalar(idx.subspan(j), counts);
}
} // namespace simd::ch07
#endif
