// 第 21 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch21 {
NibbleHistogram histogram_nibbles_scalar(Bytes) { todo("histogram_nibbles_scalar"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) NibbleHistogram histogram_nibbles_avx512(Bytes) {
  todo("histogram_nibbles_avx512");
}
#elif defined(__aarch64__)
NibbleHistogram histogram_nibbles_neon(Bytes) { todo("histogram_nibbles_neon"); }
#endif
} // namespace simd::ch21
