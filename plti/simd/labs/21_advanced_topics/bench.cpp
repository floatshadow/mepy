// histogram 在四种分布下的耗时，以及 LZ 解析中公共前缀核心所占的比重。
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <random>
#include <string>

namespace {
using namespace simd;
using namespace simd::ch21;

// 0 均匀、1 九成是 0x20、2 全部相同、3 每 256 个字节互不相同。
std::vector<std::uint8_t> make_input(int dist, std::size_t n) {
  std::mt19937 rng(0x51ad);
  std::vector<std::uint8_t> v(n);
  for (std::size_t i = 0; i < n; ++i) {
    switch (dist) {
    case 0:
      v[i] = static_cast<std::uint8_t>(rng());
      break;
    case 1:
      v[i] = rng() % 10 != 0 ? 0x20 : static_cast<std::uint8_t>(rng());
      break;
    case 2:
      v[i] = 0xFF;
      break;
    default:
      v[i] = static_cast<std::uint8_t>(i * 7);
      break;
    }
  }
  return v;
}

// 与 test.cpp 相同的词文本：32 个随机词，词长 2..8。
std::vector<std::uint8_t> word_text(std::size_t n) {
  std::mt19937 rng(0x51ad);
  std::vector<std::string> words(32);
  for (auto &w : words) {
    for (std::size_t k = 0, len = 2 + rng() % 7; k < len; ++k) {
      w.push_back(static_cast<char>('a' + rng() % 26));
    }
  }
  std::vector<std::uint8_t> v;
  while (v.size() < n) {
    for (const char c : words[rng() % words.size()]) {
      v.push_back(static_cast<std::uint8_t>(c));
    }
    v.push_back(' ');
  }
  v.resize(n);
  return v;
}

void run_histogram(benchmark::State &state, HistogramFn *fn) {
  const auto in = make_input(static_cast<int>(state.range(0)), 1 << 16);
  if (fn(in) != histogram_scalar(in)) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    auto h = fn(in);
    benchmark::DoNotOptimize(h);
  }
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(in.size()));
}

void run_lz(benchmark::State &state, CommonPrefixFn *fn) {
  const auto text = word_text(1 << 18);
  const auto depth = static_cast<unsigned>(state.range(0));
  LzStats s;
  for (auto _ : state) {
    (void)_;
    s = lz_greedy(text, fn, depth);
    benchmark::DoNotOptimize(s);
  }
  const auto n = static_cast<double>(text.size());
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(text.size()));
  state.counters["cand/byte"] = static_cast<double>(s.candidates) / n;
  state.counters["avg_len"] =
      static_cast<double>(s.matched_bytes) / static_cast<double>(s.matches);
  state.counters["ratio"] = n / static_cast<double>(s.encoded_bytes());
}

// 只测核心：两个长 n 的相同缓冲，相当于一次长度为 n 的匹配。
void run_prefix(benchmark::State &state, CommonPrefixFn *fn) {
  const auto n = static_cast<std::size_t>(state.range(0));
  const std::vector<std::uint8_t> a(n, 'x'), b(n, 'x');
  for (auto _ : state) {
    (void)_;
    Bytes x = a;
    benchmark::DoNotOptimize(x);
    auto r = fn(x, b);
    benchmark::DoNotOptimize(r);
  }
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(n));
}
} // namespace

// 自己写 main：注册时要调用 cpu 检测，不能放在静态初始化阶段。
int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  for (const auto &impl : histogram_impls()) {
    auto *fn = impl.fn;
    const std::string name = "histogram/" + std::string(impl.name);
    benchmark::RegisterBenchmark(name.c_str(), [fn](benchmark::State &s) {
      run_histogram(s, fn);
    })->DenseRange(0, 3)->ArgName("dist");
  }
  for (const auto &impl : common_prefix_impls()) {
    auto *fn = impl.fn;
    const std::string lz = "lz_greedy/" + std::string(impl.name);
    benchmark::RegisterBenchmark(lz.c_str(), [fn](benchmark::State &s) {
      run_lz(s, fn);
    })->Arg(1)->Arg(8)->Arg(64)->ArgName("depth");
    const std::string core = "common_prefix/" + std::string(impl.name);
    benchmark::RegisterBenchmark(core.c_str(), [fn](benchmark::State &s) {
      run_prefix(s, fn);
    })->Arg(16)->Arg(4096)->ArgName("n");
  }
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
