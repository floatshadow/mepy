#include "popcount_sum.hpp"

// 本文件整体带 -mavx512f -mavx512bw 编译。main 只在检测通过后调用 wide_kernel。
int wide_kernel(const std::uint64_t *p, std::size_t n) { return popcount_sum(p, n); }
