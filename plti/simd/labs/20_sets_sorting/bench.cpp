#include "kernels.hpp"
#include <algorithm>
#include <benchmark/benchmark.h>
#include <random>
#include <string>
#include <vector>

using namespace simd;
using namespace simd::ch20;

namespace {
constexpr std::size_t large_n = 1 << 16;
constexpr std::uint64_t universe = 4 * large_n; // 较大集合的密度为 1/4

std::vector<std::uint32_t> random_set(std::size_t n, std::mt19937_64 &rng) {
  std::vector<std::uint32_t> v;
  while (v.size() < n) {
    while (v.size() < n) {
      v.push_back(static_cast<std::uint32_t>(rng() % universe));
    }
    std::sort(v.begin(), v.end());
    v.erase(std::unique(v.begin(), v.end()), v.end());
  }
  return v;
}

// 较大集合 1 << 16 个元素，较小集合 large_n / ratio 个元素，两者独立地取自同一值域，
// 较小集合约有 1/4 的元素落在交集中。
void run(benchmark::State &state, IntersectFn *fn) {
  const auto ratio = static_cast<std::size_t>(state.range(0));
  std::mt19937_64 rng(0x51ad);
  const auto large = random_set(large_n, rng);
  const auto small = random_set(large_n / ratio, rng);
  std::vector<std::uint32_t> out(small.size());
  const std::size_t expected = intersect_merge(small, large, out);
  if (fn(small, large, out) != expected) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    std::size_t k = fn(small, large, out);
    benchmark::DoNotOptimize(k);
    benchmark::ClobberMemory();
  }
  state.counters["matches"] = static_cast<double>(expected);
}

// 3 个实现 x 4 个长度比 = 12 组。adaptive 只是在两者之间选择，不单独测。
const int registered = [] {
  for (const auto &impl : intersect_impls()) {
    if (impl.name == "adaptive") {
      continue;
    }
    auto *fn = impl.fn;
    benchmark::RegisterBenchmark(("intersect/" + std::string(impl.name)).c_str(),
                                 [fn](benchmark::State &s) { run(s, fn); })
        ->Arg(1)
        ->Arg(16)
        ->Arg(64)
        ->Arg(1024)
        ->ArgName("ratio");
  }
  return 0;
}();
} // namespace
