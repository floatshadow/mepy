// 第 6 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch06 {
Summary summarize_chunks(Bytes, std::span<const std::size_t>, Tree) {
  todo("summarize_chunks");
}

void prefix_sum_u8_scalar(Bytes, MutableBytes) { todo("prefix_sum_u8_scalar"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) void prefix_sum_u8_avx512(Bytes, MutableBytes) {
  todo("prefix_sum_u8_avx512");
}
#elif defined(__aarch64__)
void prefix_sum_u8_neon(Bytes, MutableBytes) { todo("prefix_sum_u8_neon"); }
#endif
} // namespace simd::ch06
