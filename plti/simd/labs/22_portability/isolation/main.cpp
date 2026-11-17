#include "popcount_sum.hpp"
#include <cstdio>

int wide_kernel(const std::uint64_t *p, std::size_t n);

int main() {
  const std::uint64_t data[4] = {1, 3, 7, 15};
  // 基线路径：直接调用 popcount_sum，不经过 wide_kernel。
  int s = popcount_sum(data, 4);
  if (__builtin_cpu_supports("avx512bw")) {
    s += wide_kernel(data, 4);
  }
  std::printf("%d\n", s);
}
