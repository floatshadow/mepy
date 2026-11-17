#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_sve.h>

#if defined(__clang__)
// zig 0.13 的驱动向编译器显式传入每个 CPU 特性的开关，其中包括 -fullfp16。
// LLVM 中 SVE 依赖 FullFP16，只写 "sve" 时 SVE 会被连带关闭，所以两者一起写。
#define SIMD_TARGET_SVE __attribute__((target("sve,fullfp16")))
#else
// GCC 的写法。本工程没有 AArch64 GCC，这一支未经编译验证。
#define SIMD_TARGET_SVE __attribute__((target("+sve")))
#endif

namespace simd::ch22 {
SIMD_TARGET_SVE std::size_t count_equal_sve(const std::uint8_t *p, std::size_t n,
                                            std::uint8_t value) {
  std::uint64_t count = 0;
  for (std::size_t i = 0; i < n; i += svcntb()) {
    // lane j 有效当且仅当 i + j < n。除最后一轮外 pg 全为真。
    const svbool_t pg = svwhilelt_b8_u64(i, n);
    // 无效 lane 不访问内存，在 x 中为 0。
    const svuint8_t x = svld1_u8(pg, p + i);
    // 比较带 pg，结果在无效 lane 上为假。cntp 数出 pg 范围内为真的 lane。
    count += svcntp_b8(pg, svcmpeq_n_u8(pg, x, value));
  }
  return count;
}

SIMD_TARGET_SVE std::size_t sve_vector_bytes() { return svcntb(); }
} // namespace simd::ch22
#endif
