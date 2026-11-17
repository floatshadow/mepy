// 第 1 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch01 {
void narrow_saturate_scalar(std::span<const std::uint16_t>, MutableBytes) {
  todo("narrow_saturate_scalar");
}

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) void
narrow_saturate_avx512(std::span<const std::uint16_t>, MutableBytes) {
  todo("narrow_saturate_avx512");
}
#elif defined(__aarch64__)
void narrow_saturate_neon(std::span<const std::uint16_t>, MutableBytes) {
  todo("narrow_saturate_neon");
}
#endif

std::int64_t sum_signed_bytes_scalar(Bytes) { todo("sum_signed_bytes_scalar"); }
std::int64_t sum_signed_bytes_native(Bytes) { todo("sum_signed_bytes_native"); }
} // namespace simd::ch01
