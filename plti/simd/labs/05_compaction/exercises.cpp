// 第 5 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch05 {
#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw,avx512vbmi2"))) std::size_t
filter_bytes_exact_avx512(Bytes, MutableBytes, std::uint8_t) {
  todo("filter_bytes_exact_avx512");
}
#elif defined(__aarch64__)
std::size_t filter_bytes_exact_neon(Bytes, MutableBytes, std::uint8_t) {
  todo("filter_bytes_exact_neon");
}
#endif

std::size_t expand_bytes_scalar(Bytes, std::span<const std::uint64_t>, MutableBytes) {
  todo("expand_bytes_scalar");
}

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw,avx512vbmi2"))) std::size_t
expand_bytes_avx512(Bytes, std::span<const std::uint64_t>, MutableBytes) {
  todo("expand_bytes_avx512");
}
#elif defined(__aarch64__)
std::size_t expand_bytes_neon(Bytes, std::span<const std::uint64_t>, MutableBytes) {
  todo("expand_bytes_neon");
}
#endif
} // namespace simd::ch05
