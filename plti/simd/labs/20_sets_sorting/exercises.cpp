// 第 20 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch20 {
void sort8_kv_scalar(std::span<std::uint32_t>, std::span<std::uint32_t>, std::size_t) {
  todo("sort8_kv_scalar");
}

#if defined(__x86_64__)
__attribute__((target("avx512f"))) void sort8_kv_avx512(std::span<std::uint32_t>,
                                                        std::span<std::uint32_t>, std::size_t) {
  todo("sort8_kv_avx512");
}
#elif defined(__aarch64__)
void sort8_kv_neon(std::span<std::uint32_t>, std::span<std::uint32_t>, std::size_t) {
  todo("sort8_kv_neon");
}
#endif
} // namespace simd::ch20
