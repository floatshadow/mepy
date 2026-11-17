// 第 9 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch09 {
#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) std::size_t count_mask_in_vector_avx512(Bytes) {
  todo("count_mask_in_vector_avx512");
}
#elif defined(__aarch64__)
std::size_t count_mask_in_vector_neon(Bytes) { todo("count_mask_in_vector_neon"); }
#endif
} // namespace simd::ch09
