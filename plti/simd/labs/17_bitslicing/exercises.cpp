// 第 17 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch17 {
Byte8 transpose8x8_inverse_swar(Byte8) { todo("transpose8x8_inverse_swar"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) void from_bitplanes64_avx512(const Planes &,
                                                                          std::uint8_t *) {
  todo("from_bitplanes64_avx512");
}
#elif defined(__aarch64__)
void from_bitplanes64_neon(const Planes &, std::uint8_t *) { todo("from_bitplanes64_neon"); }
#endif

bool pair_match_chunk(Bytes, std::uint8_t, std::uint8_t, std::span<std::uint64_t>, bool) {
  todo("pair_match_chunk");
}
} // namespace simd::ch17
