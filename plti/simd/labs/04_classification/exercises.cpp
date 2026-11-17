// 第 4 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include <arm_neon.h>
#endif

namespace simd::ch04 {
std::uint64_t whitespace64_scalar(const std::uint8_t *) { todo("whitespace64_scalar"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) std::uint64_t
whitespace64_avx512(const std::uint8_t *) {
  todo("whitespace64_avx512");
}
#elif defined(__aarch64__)
std::uint64_t whitespace64_neon(const std::uint8_t *) { todo("whitespace64_neon"); }
#endif
} // namespace simd::ch04
