// 第 7 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#include <bit>
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch07 {
AoSoA to_aosoa(std::span<const Record>) { todo("to_aosoa"); }

std::size_t select_aosoa_scalar(const AoSoA &, std::uint32_t, std::uint32_t,
                                std::span<std::uint32_t>) {
  todo("select_aosoa_scalar");
}

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512cd"))) void
histogram_conflict_avx512(std::span<const std::uint32_t>, std::span<std::uint32_t>) {
  todo("histogram_conflict_avx512");
}

__attribute__((target("avx512f"))) std::size_t
select_aosoa_avx512(const AoSoA &, std::uint32_t, std::uint32_t, std::span<std::uint32_t>) {
  todo("select_aosoa_avx512");
}
#elif defined(__aarch64__)
std::size_t select_aosoa_neon(const AoSoA &, std::uint32_t, std::uint32_t,
                              std::span<std::uint32_t>) {
  todo("select_aosoa_neon");
}
#endif
} // namespace simd::ch07
