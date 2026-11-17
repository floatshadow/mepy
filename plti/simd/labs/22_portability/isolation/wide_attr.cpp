#include "popcount_sum.hpp"

// 本文件不加 ISA 选项，只有 wide_kernel 带 target 属性。
__attribute__((target("avx512f,avx512bw"))) int wide_kernel(const std::uint64_t *p,
                                                              std::size_t n) {
  return popcount_sum(p, n);
}
