// 串行转义位图与位并行转义位图在转义稀疏与密集的输入上的对比。
// 两个原生版本只在 E 的计算上不同，其余步骤（分类、prefix XOR、输出位置）完全相同。
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <random>
#include <string>

namespace {
using namespace simd;
using namespace simd::ch12;

// backslash_percent 是反斜杠所占的百分比，其余字节取自一个 JSON 样式的字母表。
std::vector<std::uint8_t> make_input(std::size_t n, unsigned backslash_percent) {
  static constexpr char common[] = "{}[]:,\"  \nabcdefgh1234";
  std::mt19937 rng(0x51ad);
  std::vector<std::uint8_t> v(n);
  for (auto &x : v) {
    x = rng() % 100 < backslash_percent
            ? '\\'
            : static_cast<std::uint8_t>(common[rng() % (sizeof(common) - 1)]);
  }
  return v;
}

void run(benchmark::State &state, StructuralFn *fn) {
  const auto input = make_input(1 << 16, static_cast<unsigned>(state.range(0)));
  std::vector<std::size_t> out;
  out.reserve(input.size()); // 只测 kernel，不测扩容
  for (auto _ : state) {
    (void)_;
    out.clear();
    JsonState s;
    fn(input, s, out);
    benchmark::DoNotOptimize(out.data());
    benchmark::ClobberMemory();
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
  for (const auto &impl : structural_positions_impls()) {
    const std::string label = "structural/" + std::string(impl.name);
    auto *fn = impl.fn;
    benchmark::RegisterBenchmark(label.c_str(), [fn](benchmark::State &s) { run(s, fn); })
        ->Arg(0)
        ->Arg(25)
        ->ArgName("backslash_pct");
  }
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
