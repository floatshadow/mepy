// 类英文文本与全相同字符两种输入上，朴素参考、两位置预筛选与 Shift-And 的耗时。
// 计数器 cand_per_KB 是偏移 (0, m-1) 下的候选数，matches_per_KB 是匹配数。
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <string>

namespace {
using namespace simd;
using namespace simd::ch16;

constexpr std::size_t n = 1 << 16;

void run(benchmark::State &state, FindAllFn *fn) {
  const bool adversarial = state.range(0) != 0;
  const auto m = static_cast<std::size_t>(state.range(1));
  // 普通输入的模式取自文本本身，保证至少有一个匹配。对抗输入是全 'a' 文本找全 'a' 模式。
  const auto text = adversarial ? std::vector<std::uint8_t>(n, 'a') : english_like_text(n);
  const std::vector<std::uint8_t> pattern =
      adversarial ? std::vector<std::uint8_t>(m, 'a')
                  : std::vector<std::uint8_t>(text.begin() + 1000, text.begin() + 1000 + m);
  const auto expected = find_all_scalar(text, pattern);
  if (fn(text, pattern) != expected) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    Bytes t = text;
    benchmark::DoNotOptimize(t);
    auto r = fn(t, pattern);
    benchmark::DoNotOptimize(r);
  }
  const double kb = static_cast<double>(n) / 1024;
  state.counters["cand_per_KB"] =
      static_cast<double>(prefilter_candidates(text, pattern, 0, m - 1)) / kb;
  state.counters["matches_per_KB"] = static_cast<double>(expected.size()) / kb;
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(n));
}

// 2 种输入 x 2 种模式长度。
void args(benchmark::internal::Benchmark *b) {
  for (const std::int64_t adversarial : {0, 1}) {
    for (const std::int64_t m : {4, 16}) {
      b->Args({adversarial, m});
    }
  }
  b->ArgNames({"all_a", "m"});
}
} // namespace

// 自己写 main：注册时要调用 cpu:: 检测，不能放在静态初始化阶段。
int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  auto impls = find_all_impls();
  impls.push_back({"shift_and", find_all_shift_and});
  for (const auto &impl : impls) {
    const std::string label = "find_all/" + std::string(impl.name);
    auto *fn = impl.fn;
    benchmark::RegisterBenchmark(label.c_str(), [fn](benchmark::State &s) {
      run(s, fn);
    })->Apply(args);
  }
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
