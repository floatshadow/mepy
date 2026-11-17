#if defined(__x86_64__)
#include "kernels.hpp"
#include <algorithm>
#include <bit>
#include <immintrin.h>

namespace simd::ch21 {
namespace {
// 32 位计数器每 flush_bytes 个字节倒进 64 位结果一次，不会溢出。
// 2^32 - 1 以内都安全，取 64 KiB 是为了让 1e5 字节的测试也经过倒出路径。
constexpr std::size_t flush_bytes = std::size_t{1} << 16;

// 每个 32 位 lane 中低 16 位的 popcount。permutexvar 只看下标的低 4 位，
// 所以把 lane 右移 0、4、8、12 位后直接当下标，就是按 nibble 查 16 项表。
__attribute__((target("avx512f"))) __m512i popcount16(__m512i c) {
  const __m512i table = _mm512_setr_epi32(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
  __m512i s = _mm512_permutexvar_epi32(c, table);
  s = _mm512_add_epi32(s, _mm512_permutexvar_epi32(_mm512_srli_epi32(c, 4), table));
  s = _mm512_add_epi32(s, _mm512_permutexvar_epi32(_mm512_srli_epi32(c, 8), table));
  return _mm512_add_epi32(s, _mm512_permutexvar_epi32(_mm512_srli_epi32(c, 12), table));
}
} // namespace

__attribute__((target("avx512f,avx512cd"))) Histogram histogram_avx512cd(Bytes in) {
  Histogram counts{};
  alignas(64) std::uint32_t table[256];
  const __m512i zero = _mm512_setzero_si512();
  const __m512i one = _mm512_set1_epi32(1);
  const std::size_t n = in.size();
  std::size_t i = 0;
  while (n - i >= 16) {
    std::fill(table, table + 256, 0u);
    const std::size_t end = i + std::min(n - i, flush_bytes);
    for (; end - i >= 16; i += 16) {
      const __m512i idx =
          _mm512_cvtepu8_epi32(_mm_loadu_si128(reinterpret_cast<const __m128i *>(in.data() + i)));
      // conf 的 lane j 中，bit k（k < j）为 1 当且仅当 idx[k] == idx[j]。
      const __m512i conf = _mm512_conflict_epi32(idx);
      // 某个 lane 后面还有相同值，它的编号就出现在后者的 conf 中。
      // 所有 conf 按位或之后取反，剩下的是每组相同值的最后一个 lane。
      const auto last = static_cast<__mmask16>(~_mm512_reduce_or_epi32(conf));
      // 最后一个 lane 的 conf 记下了组内其余全部 lane，组的大小是 popcount + 1。
      const __m512i add = _mm512_add_epi32(popcount16(conf), one);
      // last 中的 lane 下标互不相同，scatter 不会有两个 lane 写同一个计数器。
      const __m512i old = _mm512_mask_i32gather_epi32(zero, last, idx, table, 4);
      _mm512_mask_i32scatter_epi32(table, last, idx, _mm512_add_epi32(old, add), 4);
    }
    for (std::size_t k = 0; k < 256; ++k) {
      counts[k] += table[k];
    }
  }
  for (; i < n; ++i) {
    ++counts[in[i]];
  }
  return counts;
}

__attribute__((target("avx512f,avx512bw"))) std::size_t common_prefix_avx512(Bytes a, Bytes b) {
  const std::size_t n = std::min(a.size(), b.size());
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    const __m512i x = _mm512_loadu_si512(a.data() + i);
    const __m512i y = _mm512_loadu_si512(b.data() + i);
    const __mmask64 ne = _mm512_cmpneq_epi8_mask(x, y);
    if (ne != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(ne));
    }
  }
  return i + common_prefix_scalar(a.subspan(i, n - i), b.subspan(i, n - i));
}
} // namespace simd::ch21
#endif
