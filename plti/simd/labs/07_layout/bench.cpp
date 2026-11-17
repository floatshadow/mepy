// 第 7 章基准：AoS 标量、AoS 原生、单独的 to_soa、SoA 标量、SoA 原生，以及“转换 + SoA 原生”。
// 最后一项每次迭代都重新调用 to_soa，转换成本计入时间。
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <random>
#include <string>

using namespace simd::ch07;

namespace {
constexpr std::uint32_t seed = 0x51ad;
constexpr std::uint32_t target_tag = 1;

// 选择率 1%：tag 命中 10%，value 命中 10%。选择率 50%：70% 与 71%，乘积 49.7%。
struct Data {
  std::vector<Record> rows;
  Columns cols;
  std::uint32_t threshold;
};

Data make_data(std::size_t n, int selectivity) {
  const unsigned tag_pct = selectivity == 1 ? 10 : 70;
  const unsigned value_pct = selectivity == 1 ? 10 : 71;
  std::mt19937 rng(seed);
  Data d;
  d.rows.resize(n);
  for (auto &r : d.rows) {
    r.tag = rng() % 100 < tag_pct ? target_tag : target_tag + 1;
    r.value = static_cast<std::uint32_t>(rng() % 100);
  }
  d.threshold = 100 - value_pct; // value 在 0..99 上均匀，>= threshold 的概率为 value_pct%
  d.cols = to_soa(d.rows);
  return d;
}

enum class Kind { aos, soa, convert, convert_soa };

void run(benchmark::State &state, Kind kind, SelectAosFn *aos, SelectSoaFn *soa) {
  const auto n = static_cast<std::size_t>(state.range(0));
  const Data d = make_data(n, static_cast<int>(state.range(1)));
  std::vector<std::uint32_t> out(n);
  const std::size_t expected = select_aos_scalar(d.rows, target_tag, d.threshold, out);
  std::size_t k = 0;
  for (auto _ : state) {
    (void)_;
    if (kind == Kind::aos) {
      k = aos(d.rows, target_tag, d.threshold, out);
    } else if (kind == Kind::soa) {
      k = soa(d.cols, target_tag, d.threshold, out);
    } else if (kind == Kind::convert) {
      const Columns cols = to_soa(d.rows);
      benchmark::DoNotOptimize(cols.tags.data());
      k = expected; // 只测转换
    } else {
      const Columns cols = to_soa(d.rows);
      k = soa(cols, target_tag, d.threshold, out);
    }
    benchmark::DoNotOptimize(k);
    benchmark::ClobberMemory();
  }
  if (k != expected) {
    state.SkipWithError("结果个数与标量参考不一致");
    return;
  }
  state.SetItemsProcessed(state.iterations() * static_cast<std::int64_t>(n));
  state.counters["selected"] = static_cast<double>(expected) / static_cast<double>(n);
}

void args(benchmark::internal::Benchmark *b) {
  for (const int n : {4096, 1 << 20}) {
    for (const int sel : {1, 50}) {
      b->Args({n, sel});
    }
  }
  b->ArgNames({"n", "sel_pct"});
}
} // namespace

int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  // impls() 的最后一项是本机可用的原生实现；只有标量时不注册原生基准。
  const auto aos = select_aos_impls();
  const auto soa = select_soa_impls();
  benchmark::RegisterBenchmark("aos/scalar", [&](auto &s) {
    run(s, Kind::aos, select_aos_scalar, nullptr);
  })->Apply(args);
  benchmark::RegisterBenchmark("to_soa", [&](auto &s) {
    run(s, Kind::convert, nullptr, nullptr);
  })->Apply(args);
  benchmark::RegisterBenchmark("soa/scalar", [&](auto &s) {
    run(s, Kind::soa, nullptr, select_soa_scalar);
  })->Apply(args);
  if (aos.size() > 1 && soa.size() > 1) {
    const auto aos_fn = aos.back().fn;
    const auto soa_fn = soa.back().fn;
    const std::string native(aos.back().name);
    benchmark::RegisterBenchmark(("aos/" + native).c_str(), [=](auto &s) {
      run(s, Kind::aos, aos_fn, nullptr);
    })->Apply(args);
    benchmark::RegisterBenchmark(("soa/" + native).c_str(), [=](auto &s) {
      run(s, Kind::soa, nullptr, soa_fn);
    })->Apply(args);
    benchmark::RegisterBenchmark(("to_soa+soa/" + native).c_str(), [=](auto &s) {
      run(s, Kind::convert_soa, nullptr, soa_fn);
    })->Apply(args);
  }
  benchmark::AddCustomContext("seed", std::to_string(seed));
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
