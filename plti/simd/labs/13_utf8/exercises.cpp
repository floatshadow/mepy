// 第 13 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch13 {
void Utf8Stream::feed(Bytes) { todo("Utf8Stream::feed"); }
bool Utf8Stream::finish() { todo("Utf8Stream::finish"); }

std::size_t first_error_scalar(Bytes) { todo("first_error_scalar"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) std::size_t first_error_avx512(Bytes) {
  todo("first_error_avx512");
}
#elif defined(__aarch64__)
std::size_t first_error_neon(Bytes) { todo("first_error_neon"); }
#endif
} // namespace simd::ch13
