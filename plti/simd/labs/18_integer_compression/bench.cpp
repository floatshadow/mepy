#include "06_prefix_state/kernels.hpp"
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <cstring>
#include <random>
#include <string>
#include <vector>

using namespace simd;
using namespace simd::ch18;

namespace {
constexpr std::size_t n = 1 << 16;

// small：7/8 的值落在 0..255（1 字节），其余均匀取 2..4 字节长度。
// mixed：长度在 1..4 中均匀选取，值在该长度的范围内均匀选取。
std::vector<std::uint32_t> make_values(bool mixed) {
  std::mt19937 rng(0x51ad);
  std::vector<std::uint32_t> v(n);
  for (auto &x : v) {
    const unsigned len = mixed ? 1 + rng() % 4 : rng() % 8 != 0 ? 1 : 2 + rng() % 3;
    const std::uint32_t lo = len == 1 ? 0 : 1u << (8 * (len - 1));
    const std::uint32_t span = len == 4 ? 0xFFFFFFFFu - lo : (1u << (8 * len)) - lo;
    x = lo + static_cast<std::uint32_t>(rng() % span);
  }
  return v;
}

void report(benchmark::State &state, const Encoded &e) {
  const double count = static_cast<double>(n);
  state.counters["bytes_per_int"] =
      static_cast<double>(e.controls.size() + e.data.size()) / count;
  // 每次迭代处理 n 个整数；kInvert 把"每秒整数个数"变成"每个整数的秒数"，输出带 SI 前缀。
  state.counters["time_per_int"] = benchmark::Counter(
      count, benchmark::Counter::kIsIterationInvariantRate | benchmark::Counter::kInvert);
}

void run_decode(benchmark::State &state, DecodeFn *fn, bool mixed) {
  const auto v = make_values(mixed);
  const Encoded e = encode(v);
  std::vector<std::uint32_t> out(n);
  if (!fn(e, out) || out != v) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    benchmark::DoNotOptimize(fn(e, out));
    benchmark::ClobberMemory();
  }
  report(state, e);
}

// 解码后再用第 6 章的 delta 解码恢复绝对值，两遍分开执行。
void run_decode_then_delta(benchmark::State &state, DecodeFn *fn, bool mixed) {
  const auto v = make_values(mixed);
  const Encoded e = encode(v);
  auto *delta = ch06::delta_decode_impls().back().fn;
  std::vector<std::uint32_t> out(n);
  for (auto _ : state) {
    (void)_;
    benchmark::DoNotOptimize(fn(e, out));
    benchmark::DoNotOptimize(delta(out, out, 0));
    benchmark::ClobberMemory();
  }
  report(state, e);
}

// 参照：把未压缩的 uint32 原样复制一遍，读写各 4 字节每整数。
void run_copy(benchmark::State &state) {
  const auto v = make_values(false);
  std::vector<std::uint32_t> out(n);
  for (auto _ : state) {
    (void)_;
    std::memcpy(out.data(), v.data(), n * sizeof(std::uint32_t));
    benchmark::ClobberMemory();
  }
  report(state, Encoded{n, {}, std::vector<std::uint8_t>(4 * n)});
}

// 每个实现 2 种分布；原生实现另测 2 组"解码 + delta"，再加 1 组复制参照。
const int registered = [] {
  const auto impls = decode_impls();
  for (const auto &impl : impls) {
    auto *fn = impl.fn;
    const std::string name(impl.name);
    for (const bool mixed : {false, true}) {
      const std::string dist = mixed ? "mixed" : "small";
      benchmark::RegisterBenchmark(("decode/" + dist + "/" + name).c_str(),
                                   [fn, mixed](benchmark::State &s) { run_decode(s, fn, mixed); });
      if (&impl == &impls.back() && impls.size() > 1) {
        benchmark::RegisterBenchmark(
            ("decode_delta/" + dist + "/" + name).c_str(),
            [fn, mixed](benchmark::State &s) { run_decode_then_delta(s, fn, mixed); });
      }
    }
  }
  benchmark::RegisterBenchmark("copy_u32", run_copy);
  return 0;
}();
} // namespace
