#if defined(__x86_64__)
#include "kernels.hpp"
#include <immintrin.h>

namespace simd::ch08 {
namespace {
// 合并树：前一半与后一半各自合并，再相加，共 log2(K) 层，同一层的加法互相独立。
// 用递归模板写。按 acc 下标写成双重循环时，GCC 14 在主循环之后把整个 acc 数组写到栈上再读回。
template <int K> __attribute__((target("avx512f"))) inline __m512 merge(const __m512 *acc) {
  if constexpr (K == 1) {
    return acc[0];
  } else {
    return _mm512_add_ps(merge<K / 2>(acc), merge<K / 2>(acc + K / 2));
  }
}

// K 个独立累加器。acc[k] 只依赖它自己上一轮的值，K 条链互不等待。
template <int K>
__attribute__((target("avx512f"))) inline float sum_avx512_chains(std::span<const float> in) {
  constexpr std::size_t step = 16 * K;
  const float *p = in.data();
  const std::size_t n = in.size();
  __m512 acc[K];
  for (int k = 0; k < K; ++k) {
    acc[k] = _mm512_setzero_ps();
  }
  std::size_t i = 0;
  for (; n - i >= step; i += step) {
    for (int k = 0; k < K; ++k) {
      acc[k] = _mm512_add_ps(acc[k], _mm512_loadu_ps(p + i + 16 * k));
    }
  }
  // 不足一轮的剩余整向量都加到 acc[0]。
  for (; n - i >= 16; i += 16) {
    acc[0] = _mm512_add_ps(acc[0], _mm512_loadu_ps(p + i));
  }
  // 先把 K 个累加器合并成一个，再横向归约 16 个 lane。
  float s = _mm512_reduce_add_ps(merge<K>(acc));
  for (; i < n; ++i) {
    s += p[i];
  }
  return s;
}
} // namespace

__attribute__((target("avx512f"))) float sum_avx512_1(std::span<const float> in) {
  return sum_avx512_chains<1>(in);
}
__attribute__((target("avx512f"))) float sum_avx512_2(std::span<const float> in) {
  return sum_avx512_chains<2>(in);
}
__attribute__((target("avx512f"))) float sum_avx512_4(std::span<const float> in) {
  return sum_avx512_chains<4>(in);
}
__attribute__((target("avx512f"))) float sum_avx512_8(std::span<const float> in) {
  return sum_avx512_chains<8>(in);
}
__attribute__((target("avx512f"))) float sum_avx512_16(std::span<const float> in) {
  return sum_avx512_chains<16>(in);
}

__attribute__((target("avx512f"))) float sum_avx512_unroll4(std::span<const float> in) {
  const float *p = in.data();
  const std::size_t n = in.size();
  __m512 acc = _mm512_setzero_ps();
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    // 一轮写了四次加法，但每次都读上一句写的 acc，依赖链与 sum_avx512_1 一样长。
    acc = _mm512_add_ps(acc, _mm512_loadu_ps(p + i));
    acc = _mm512_add_ps(acc, _mm512_loadu_ps(p + i + 16));
    acc = _mm512_add_ps(acc, _mm512_loadu_ps(p + i + 32));
    acc = _mm512_add_ps(acc, _mm512_loadu_ps(p + i + 48));
  }
  for (; n - i >= 16; i += 16) {
    acc = _mm512_add_ps(acc, _mm512_loadu_ps(p + i));
  }
  float s = _mm512_reduce_add_ps(acc);
  for (; i < n; ++i) {
    s += p[i];
  }
  return s;
}
} // namespace simd::ch08
#endif
