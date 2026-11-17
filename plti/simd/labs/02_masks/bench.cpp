// find_first_of 在不同首个命中位置下的耗时。命中位置决定扫描了多少块，
// 也决定"每块立即测试"与"每 4 块合并测试"两种策略各执行多少次分支。
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <array>
#include <random>
#include <string>

namespace {
using namespace simd;
using namespace simd::ch02;

const std::array<std::uint8_t, 4> needles = {',', ';', '\n', '"'};
constexpr std::int64_t miss = -1;

void run(benchmark::State &state, FindFirstFn *fn) {
  const auto n = static_cast<std::size_t>(state.range(0));
  const std::int64_t hit = state.range(1);
  // 背景字节取 'a'..'z'，不含任何 needle；hit >= 0 时只在该位置放一个命中。
  std::vector<std::uint8_t> input(n);
  std::mt19937 rng(0x51ad);
  for (auto &x : input) {
    x = static_cast<std::uint8_t>('a' + rng() % 26);
  }
  const std::size_t expected = hit == miss ? n : static_cast<std::size_t>(hit);
  if (hit != miss) {
    input[expected] = ',';
  }
  if (fn(input, needles) != expected) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    Bytes in = input;
    benchmark::DoNotOptimize(in);
    auto r = fn(in, needles);
    benchmark::DoNotOptimize(r);
  }
  // 按实际扫描到的字节数计吞吐量：命中后的字节不读。
  const auto scanned = static_cast<std::int64_t>(hit == miss ? n : expected + 1);
  state.SetBytesProcessed(state.iterations() * scanned);
}

// 7 种 (n, hit) 组合。n=4096 时 hit=4096 越界，等同于不命中，所以不列。
void args(benchmark::internal::Benchmark *b) {
  for (const std::int64_t n : {4096, 1 << 16}) {
    for (const std::int64_t hit : {std::int64_t{0}, std::int64_t{64}, std::int64_t{4096}, miss}) {
      if (hit < n) {
        b->Args({n, hit});
      }
    }
  }
  b->ArgNames({"n", "hit"});
}

} // namespace

// 自己写 main：注册时要调用 cpu:: 检测，不能放在静态初始化阶段。
int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  for (const auto &impl : find_first_of_impls()) {
    const std::string label = "find_first_of/" + std::string(impl.name);
    auto *fn = impl.fn;
    benchmark::RegisterBenchmark(label.c_str(), [fn](benchmark::State &s) {
      run(s, fn);
    })->Apply(args);
  }
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
