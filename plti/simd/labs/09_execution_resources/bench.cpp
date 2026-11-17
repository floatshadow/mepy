// count_structural 的两种分类方式 × 三种展开量，加上标量参考，各在两种长度下计时。
// 4096 字节在 L1 中，65536 字节超过本机 48 KiB 的 L1D 但在 L2 中。
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <random>
#include <string>

namespace {
using namespace simd;
using namespace simd::ch09;

// 类 JSON 文本：14 个字符中有 6 个标点，标点约占 3/7。
// 各 SIMD 变体的指令序列不依赖数据，分布只影响计数结果。
std::vector<std::uint8_t> make_input(std::size_t n) {
  static constexpr char alphabet[] = R"({}[],:"abc 123)";
  std::mt19937 rng(0x51ad);
  std::vector<std::uint8_t> v(n);
  for (auto &x : v) {
    x = static_cast<std::uint8_t>(alphabet[rng() % (sizeof(alphabet) - 1)]);
  }
  return v;
}

void run(benchmark::State &state, CountFn *fn) {
  const auto n = static_cast<std::size_t>(state.range(0));
  const auto input = make_input(n);
  if (fn(input) != count_structural_scalar(input)) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    Bytes in = input;
    benchmark::DoNotOptimize(in);
    auto r = fn(in);
    benchmark::DoNotOptimize(r);
  }
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(n));
}
} // namespace

// 自己写 main：注册时要调用 cpu:: 检测，不能放在静态初始化阶段。
int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  for (const auto &impl : count_structural_impls()) {
    const std::string label = "count/" + std::string(impl.name);
    auto *fn = impl.fn;
    benchmark::RegisterBenchmark(label.c_str(), [fn](benchmark::State &s) {
      run(s, fn);
    })->Arg(4096)->Arg(1 << 16)->ArgName("n");
  }
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
