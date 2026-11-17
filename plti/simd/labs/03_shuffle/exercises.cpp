// 第 3 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch03 {
void reverse_bytes_scalar(MutableBytes) { todo("reverse_bytes_scalar"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) void reverse_bytes_avx512(MutableBytes) {
  todo("reverse_bytes_avx512");
}
#elif defined(__aarch64__)
void reverse_bytes_neon(MutableBytes) { todo("reverse_bytes_neon"); }
#endif

void transpose8x8_u16_scalar(Matrix8 &) { todo("transpose8x8_u16_scalar"); }

#if defined(__x86_64__)
__attribute__((target("sse2"))) void transpose8x8_u16_sse2(Matrix8 &) {
  todo("transpose8x8_u16_sse2");
}
#elif defined(__aarch64__)
void transpose8x8_u16_neon(Matrix8 &) { todo("transpose8x8_u16_neon"); }
#endif
} // namespace simd::ch03
