#include "kernels.hpp"
#include <algorithm>
#include <cstring>
#include <numeric>
#include <random>

namespace simd::ch10 {
std::uint64_t sum_u64_scalar(std::span<const std::uint64_t> in) {
  std::uint64_t sum = 0;
  for (const std::uint64_t x : in) {
    sum += x;
  }
  return sum;
}

void copy_memcpy(Bytes in, MutableBytes out) {
  // 空 span 的指针可以是 nullptr，而 memcpy 的指针参数即使在长度为 0 时也必须有效。
  if (!in.empty()) {
    std::memcpy(out.data(), in.data(), in.size());
  }
}

std::vector<std::uint32_t> make_cycle(std::size_t nodes, std::size_t stride, std::uint32_t seed) {
  std::vector<std::uint32_t> next(nodes * stride, 0);
  // order[0] = 0 固定为起点，其余节点随机排列，再按 order 的顺序首尾相连。
  std::vector<std::uint32_t> order(nodes);
  std::iota(order.begin(), order.end(), 0u);
  std::mt19937 rng(seed);
  std::shuffle(order.begin() + 1, order.end(), rng);
  for (std::size_t k = 0; k < nodes; ++k) {
    const std::size_t from = order[k] * stride;
    const std::size_t to = order[(k + 1) % nodes] * stride;
    next[from] = static_cast<std::uint32_t>(to);
  }
  return next;
}
} // namespace simd::ch10
