#pragma once
#include <bit>
#include <cstddef>
#include <cstdint>

// main.cpp 与 wide.cpp 都会实例化这个 inline 函数和它调用的 std::popcount。
inline int popcount_sum(const std::uint64_t *p, std::size_t n) {
  int s = 0;
  for (std::size_t i = 0; i < n; ++i) {
    s += std::popcount(p[i]);
  }
  return s;
}
