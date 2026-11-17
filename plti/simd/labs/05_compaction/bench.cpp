#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <random>
#include <string>
#include <vector>

using namespace simd;
using namespace simd::ch05;

namespace {
constexpr std::uint32_t seed = 0x51ad;

// 阈值固定为 128：被选字节取 128..255，未选字节取 0..127。
// segmented=false 时每个字节独立地以 rate% 的概率被选。segmented=true 时选择段与
// 非选择段交替出现，一对段的平均长度为 256 字节，选择段平均占 rate%。
std::vector<std::uint8_t> make_input(std::size_t n, int rate, bool segmented) {
  std::mt19937 rng(seed);
  std::vector<std::uint8_t> in(n);
  auto value = [&](bool keep) {
    return static_cast<std::uint8_t>(keep ? 128 + rng() % 128 : rng() % 128);
  };
  if (!segmented) {
    for (auto &x : in) {
      x = value(static_cast<int>(rng() % 100) < rate);
    }
    return in;
  }
  const unsigned on_mean = 256u * static_cast<unsigned>(rate) / 100;
  const unsigned off_mean = 256u - on_mean;
  for (std::size_t i = 0; i < n;) {
    for (std::size_t e = std::min(n, i + rng() % (2 * on_mean + 1)); i < e; ++i) {
      in[i] = value(true);
    }
    for (std::size_t e = std::min(n, i + rng() % (2 * off_mean + 1)); i < e; ++i) {
      in[i] = value(false);
    }
  }
  return in;
}

void run(benchmark::State &state, FilterFn *fn, bool segmented) {
  const auto n = static_cast<std::size_t>(state.range(0));
  const auto rate = static_cast<int>(state.range(1));
  const auto in = make_input(n, rate, segmented);
  std::vector<std::uint8_t> out(n);
  const std::size_t expected = filter_bytes_scalar(in, out, 128);
  if (fn(in, out, 128) != expected) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    std::size_t k = fn(in, out, 128);
    benchmark::DoNotOptimize(k);
    benchmark::ClobberMemory();
  }
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(n));
  state.counters["kept"] = static_cast<double>(expected) / static_cast<double>(n);
}

// 每个实现 16 组：随机选择在两种长度下取 6 个选择率；连续成段选择只在 4096 下
// 取 1/10/50/90%（0% 与 100% 时两种分布相同）。
const int registered = [] {
  for (const auto &impl : filter_bytes_impls()) {
    auto *fn = impl.fn;
    const std::string name(impl.name);
    benchmark::RegisterBenchmark(("filter/random/" + name).c_str(), [fn](benchmark::State &s) {
      run(s, fn, false);
    })->ArgsProduct({{4096, 1 << 20}, {0, 1, 10, 50, 90, 100}})->ArgNames({"n", "rate"});
    benchmark::RegisterBenchmark(("filter/segmented/" + name).c_str(), [fn](benchmark::State &s) {
      run(s, fn, true);
    })->ArgsProduct({{4096}, {1, 10, 50, 90}})->ArgNames({"n", "rate"});
  }
  return 0;
}();
} // namespace
