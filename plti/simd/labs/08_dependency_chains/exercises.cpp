// 第 8 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch08 {
float dot_scalar(std::span<const float>, std::span<const float>) { todo("dot_scalar"); }

#if defined(__x86_64__)
namespace {
// K 个 __m512 累加器，每轮读 a、b 各 16 * K 个 float，用 _mm512_fmadd_ps 更新。
template <int K>
__attribute__((target("avx512f"))) float dot_avx512_chains(std::span<const float>,
                                                           std::span<const float>) {
  todo("dot_avx512");
}
} // namespace

__attribute__((target("avx512f"))) float dot_avx512_1(std::span<const float> a,
                                                      std::span<const float> b) {
  return dot_avx512_chains<1>(a, b);
}
__attribute__((target("avx512f"))) float dot_avx512_2(std::span<const float> a,
                                                      std::span<const float> b) {
  return dot_avx512_chains<2>(a, b);
}
__attribute__((target("avx512f"))) float dot_avx512_4(std::span<const float> a,
                                                      std::span<const float> b) {
  return dot_avx512_chains<4>(a, b);
}
__attribute__((target("avx512f"))) float dot_avx512_8(std::span<const float> a,
                                                      std::span<const float> b) {
  return dot_avx512_chains<8>(a, b);
}
#elif defined(__aarch64__)
namespace {
// K 个 float32x4_t 累加器，用 vfmaq_f32 更新，最后 vaddvq_f32。
template <int K> float dot_neon_chains(std::span<const float>, std::span<const float>) {
  todo("dot_neon");
}
} // namespace

float dot_neon_1(std::span<const float> a, std::span<const float> b) {
  return dot_neon_chains<1>(a, b);
}
float dot_neon_2(std::span<const float> a, std::span<const float> b) {
  return dot_neon_chains<2>(a, b);
}
float dot_neon_4(std::span<const float> a, std::span<const float> b) {
  return dot_neon_chains<4>(a, b);
}
float dot_neon_8(std::span<const float> a, std::span<const float> b) {
  return dot_neon_chains<8>(a, b);
}
#endif

namespace {
// K 条线性同余链放在 K 个局部变量（或 std::uint64_t x[K]）中，内层对 k 循环。
template <int K> std::uint64_t lcg_chains(std::uint64_t, std::size_t) { todo("lcg_chains"); }
} // namespace

std::uint64_t lcg_chains_1(std::uint64_t seed, std::size_t steps) {
  return lcg_chains<1>(seed, steps);
}
std::uint64_t lcg_chains_2(std::uint64_t seed, std::size_t steps) {
  return lcg_chains<2>(seed, steps);
}
std::uint64_t lcg_chains_4(std::uint64_t seed, std::size_t steps) {
  return lcg_chains<4>(seed, steps);
}
std::uint64_t lcg_chains_8(std::uint64_t seed, std::size_t steps) {
  return lcg_chains<8>(seed, steps);
}
} // namespace simd::ch08
