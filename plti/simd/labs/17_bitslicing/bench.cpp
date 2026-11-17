// 64 字节块转成位平面的成本，即 17.6 节的 C。输入 4096 字节，位于 L1。
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <random>
#include <string>
#include <vector>

namespace {
using namespace simd;
using namespace simd::ch17;

void run(benchmark::State &state, PlanesFn *fn) {
  std::vector<std::uint8_t> input(4096);
  std::mt19937 rng(0x51ad);
  for (auto &x : input) {
    x = static_cast<std::uint8_t>(rng());
  }
  for (auto _ : state) {
    (void)_;
    const std::uint8_t *p = input.data();
    benchmark::DoNotOptimize(p);
    // 把各块的平面 XOR 起来，结果依赖每一块，编译器不能省掉任何一次调用。
    std::uint64_t sink = 0;
    for (std::size_t i = 0; i < input.size(); i += 64) {
      const Planes planes = fn(p + i);
      for (const std::uint64_t x : planes) {
        sink ^= x;
      }
    }
    benchmark::DoNotOptimize(sink);
  }
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(input.size()));
}
} // namespace

// 自己写 main：注册时要调用 cpu:: 检测，不能放在静态初始化阶段。
int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  for (const auto &impl : bitplanes64_impls()) {
    const std::string label = "bitplanes64/" + std::string(impl.name);
    auto *fn = impl.fn;
    benchmark::RegisterBenchmark(label.c_str(), [fn](benchmark::State &s) { run(s, fn); });
  }
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
