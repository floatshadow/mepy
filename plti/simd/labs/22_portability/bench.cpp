#include "kernels.hpp"
#include <algorithm>
#include <benchmark/benchmark.h>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace simd;
using namespace simd::ch22;

namespace {
constexpr std::uint32_t seed = 0x51ad;

// 每次迭代把 n = 1..127 各调用一次，报告平均每次调用的时间。
// shuffled=false 时按 1, 2, ..., 127 的顺序调用，尾部长度的变化有规律；
// shuffled=true 时用固定种子打乱顺序，尾部循环的退出分支更难预测。
void run(benchmark::State &state, CountFn *fn, bool shuffled) {
  std::mt19937 rng(seed);
  std::vector<std::uint8_t> data(128);
  for (auto &x : data) {
    x = static_cast<std::uint8_t>(rng() % 4); // 约四分之一的字节是 0
  }
  std::vector<std::size_t> lengths(127);
  std::iota(lengths.begin(), lengths.end(), std::size_t{1});
  if (shuffled) {
    std::shuffle(lengths.begin(), lengths.end(), rng);
  }
  for (const auto n : lengths) {
    if (fn(data.data(), n, 0) != static_cast<std::size_t>(std::count(data.begin(),
                                                                       data.begin() + n, 0))) {
      state.SkipWithError("基准前正确性检查失败");
      return;
    }
  }
  for (auto _ : state) {
    (void)_;
    std::size_t total = 0;
    for (const auto n : lengths) {
      const std::uint8_t *p = data.data();
      benchmark::DoNotOptimize(p);
      total += fn(p, n, 0);
    }
    benchmark::DoNotOptimize(total);
  }
  // kInvert 把"每秒调用次数"换成"每次调用的秒数"。
  state.counters["per_call"] = benchmark::Counter(
      static_cast<double>(lengths.size()),
      benchmark::Counter::kIsIterationInvariantRate | benchmark::Counter::kInvert);
}

// 每个实现两组：顺序长度与打乱长度。本机共 8 组。
const int registered = [] {
  for (const auto &impl : count_equal_impls()) {
    auto *fn = impl.fn;
    const std::string name(impl.name);
    benchmark::RegisterBenchmark(("tail/sequential/" + name).c_str(),
                                 [fn](benchmark::State &s) { run(s, fn, false); });
    benchmark::RegisterBenchmark(("tail/shuffled/" + name).c_str(),
                                 [fn](benchmark::State &s) { run(s, fn, true); });
  }
  return 0;
}();
} // namespace
