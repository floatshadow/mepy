#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>

namespace simd::ch08 {
namespace {
// 合并树，写法与理由同 x86.cpp 的 merge。
template <int K> inline float32x4_t merge(const float32x4_t *acc) {
  if constexpr (K == 1) {
    return acc[0];
  } else {
    return vaddq_f32(merge<K / 2>(acc), merge<K / 2>(acc + K / 2));
  }
}

// 与 x86.cpp 的 sum_avx512_chains 结构相同，向量宽度为 4 个 float。
template <int K> float sum_neon_chains(std::span<const float> in) {
  constexpr std::size_t step = 4 * K;
  const float *p = in.data();
  const std::size_t n = in.size();
  float32x4_t acc[K];
  for (int k = 0; k < K; ++k) {
    acc[k] = vdupq_n_f32(0.0f);
  }
  std::size_t i = 0;
  for (; n - i >= step; i += step) {
    for (int k = 0; k < K; ++k) {
      acc[k] = vaddq_f32(acc[k], vld1q_f32(p + i + 4 * k));
    }
  }
  for (; n - i >= 4; i += 4) {
    acc[0] = vaddq_f32(acc[0], vld1q_f32(p + i));
  }
  // vaddvq_f32 横向相加 4 个 lane：先相邻成对相加，再把两个部分和相加。
  float s = vaddvq_f32(merge<K>(acc));
  for (; i < n; ++i) {
    s += p[i];
  }
  return s;
}
} // namespace

float sum_neon_1(std::span<const float> in) { return sum_neon_chains<1>(in); }
float sum_neon_2(std::span<const float> in) { return sum_neon_chains<2>(in); }
float sum_neon_4(std::span<const float> in) { return sum_neon_chains<4>(in); }
float sum_neon_8(std::span<const float> in) { return sum_neon_chains<8>(in); }

float sum_neon_unroll4(std::span<const float> in) {
  const float *p = in.data();
  const std::size_t n = in.size();
  float32x4_t acc = vdupq_n_f32(0.0f);
  std::size_t i = 0;
  for (; n - i >= 16; i += 16) {
    // 四次加法都更新同一个 acc，仍是一条依赖链。
    acc = vaddq_f32(acc, vld1q_f32(p + i));
    acc = vaddq_f32(acc, vld1q_f32(p + i + 4));
    acc = vaddq_f32(acc, vld1q_f32(p + i + 8));
    acc = vaddq_f32(acc, vld1q_f32(p + i + 12));
  }
  for (; n - i >= 4; i += 4) {
    acc = vaddq_f32(acc, vld1q_f32(p + i));
  }
  float s = vaddvq_f32(acc);
  for (; i < n; ++i) {
    s += p[i];
  }
  return s;
}
} // namespace simd::ch08
#endif
