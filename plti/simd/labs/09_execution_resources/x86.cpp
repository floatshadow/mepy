#if defined(__x86_64__)
#include "kernels.hpp"
#include <bit>
#include <immintrin.h>

namespace simd::ch09 {
namespace {
// 第 4 章查表版的分类，拆成两部分：构造函数在循环外准备三个常量，operator() 是每块的工作。
struct Lookup {
  __m512i lo_table;
  __m512i hi_table;
  __m512i nibble;

  __attribute__((target("avx512f,avx512bw"))) Lookup()
      : lo_table(_mm512_broadcast_i32x4(
            _mm_loadu_si128(reinterpret_cast<const __m128i *>(ch04::structural_tables.lo.data())))),
        hi_table(_mm512_broadcast_i32x4(
            _mm_loadu_si128(reinterpret_cast<const __m128i *>(ch04::structural_tables.hi.data())))),
        nibble(_mm512_set1_epi8(0x0F)) {}

  __attribute__((target("avx512f,avx512bw"))) __mmask64 operator()(const std::uint8_t *p) const {
    const __m512i x = _mm512_loadu_si512(p);
    const __m512i lo = _mm512_and_si512(x, nibble);
    const __m512i hi = _mm512_and_si512(_mm512_srli_epi16(x, 4), nibble);
    return _mm512_test_epi8_mask(_mm512_shuffle_epi8(lo_table, lo),
                                 _mm512_shuffle_epi8(hi_table, hi));
  }
};

// 第 4 章比较版的分类：六个广播常量在循环外准备。
struct Compare {
  __m512i c[6];

  __attribute__((target("avx512f,avx512bw"))) Compare()
      : c{_mm512_set1_epi8(','), _mm512_set1_epi8(':'), _mm512_set1_epi8('['),
          _mm512_set1_epi8(']'), _mm512_set1_epi8('{'), _mm512_set1_epi8('}')} {}

  __attribute__((target("avx512f,avx512bw"))) __mmask64 operator()(const std::uint8_t *p) const {
    const __m512i x = _mm512_loadu_si512(p);
    return _mm512_cmpeq_epi8_mask(x, c[0]) | _mm512_cmpeq_epi8_mask(x, c[1]) |
           _mm512_cmpeq_epi8_mask(x, c[2]) | _mm512_cmpeq_epi8_mask(x, c[3]) |
           _mm512_cmpeq_epi8_mask(x, c[4]) | _mm512_cmpeq_epi8_mask(x, c[5]);
  }
};

// 每轮 U 块，块 k 的计数进入 acc[k]。U 个累加器互不依赖，popcount 之后的加法
// 不会串成一条长链。
template <class Classify, unsigned U>
__attribute__((target("avx512f,avx512bw"))) std::size_t count_blocks(Bytes in) {
  const Classify classify;
  const std::uint8_t *p = in.data();
  const std::size_t n = in.size();
  std::size_t acc[U] = {};
  std::size_t i = 0;
  for (; n - i >= 64 * U; i += 64 * U) {
    // 要求编译器完全展开：不展开时 acc 只能按下标留在栈上（9.3 节）。
#pragma GCC unroll 16
    for (unsigned k = 0; k < U; ++k) {
      acc[k] += static_cast<std::size_t>(std::popcount(classify(p + i + 64 * k)));
    }
  }
  for (; n - i >= 64; i += 64) {
    acc[0] += static_cast<std::size_t>(std::popcount(classify(p + i)));
  }
  std::size_t count = 0;
  for (unsigned k = 0; k < U; ++k) {
    count += acc[k];
  }
  return count + count_structural_scalar(in.subspan(i));
}
} // namespace

__attribute__((target("avx512f,avx512bw"))) std::size_t count_lookup_avx512_u1(Bytes in) {
  return count_blocks<Lookup, 1>(in);
}
__attribute__((target("avx512f,avx512bw"))) std::size_t count_lookup_avx512_u2(Bytes in) {
  return count_blocks<Lookup, 2>(in);
}
__attribute__((target("avx512f,avx512bw"))) std::size_t count_lookup_avx512_u4(Bytes in) {
  return count_blocks<Lookup, 4>(in);
}
__attribute__((target("avx512f,avx512bw"))) std::size_t count_cmp_avx512_u1(Bytes in) {
  return count_blocks<Compare, 1>(in);
}
__attribute__((target("avx512f,avx512bw"))) std::size_t count_cmp_avx512_u2(Bytes in) {
  return count_blocks<Compare, 2>(in);
}
__attribute__((target("avx512f,avx512bw"))) std::size_t count_cmp_avx512_u4(Bytes in) {
  return count_blocks<Compare, 4>(in);
}
} // namespace simd::ch09
#endif
