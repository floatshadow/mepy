// validate 在三种文本分布与两种长度下的吞吐量。分布决定 ASCII 快路径被走到的比例：
// 全 ASCII 每块都跳过查表，混合文本几乎每块都含多字节字符，全 4 字节字符没有 ASCII。
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <random>
#include <string>

namespace {
using namespace simd;
using namespace simd::ch13;

enum Kind : std::int64_t { kAscii = 0, kMixed = 1, kFourByte = 2 };

void append_utf8(std::vector<std::uint8_t> &out, std::uint32_t cp) {
  if (cp < 0x80) {
    out.push_back(static_cast<std::uint8_t>(cp));
  } else if (cp < 0x10000) { // 本文件只生成 ASCII、三字节与四字节字符
    out.push_back(static_cast<std::uint8_t>(0xE0 | (cp >> 12)));
    out.push_back(static_cast<std::uint8_t>(0x80 | ((cp >> 6) & 0x3F)));
    out.push_back(static_cast<std::uint8_t>(0x80 | (cp & 0x3F)));
  } else {
    out.push_back(static_cast<std::uint8_t>(0xF0 | (cp >> 18)));
    out.push_back(static_cast<std::uint8_t>(0x80 | ((cp >> 12) & 0x3F)));
    out.push_back(static_cast<std::uint8_t>(0x80 | ((cp >> 6) & 0x3F)));
    out.push_back(static_cast<std::uint8_t>(0x80 | (cp & 0x3F)));
  }
}

// 恰好 n 字节的合法文本。混合文本中每个字符以 1/2 概率取 ASCII 字母，
// 否则取 CJK 统一汉字 U+4E00..U+9FFF；末尾放不下一个完整字符时用 ASCII 补齐。
std::vector<std::uint8_t> make_input(std::size_t n, Kind kind) {
  std::mt19937 rng(0x13);
  std::vector<std::uint8_t> out;
  while (out.size() + 4 <= n) {
    std::uint32_t cp = 'a' + rng() % 26;
    if (kind == kMixed && rng() % 2 == 0) {
      cp = 0x4E00 + rng() % (0x9FFF - 0x4E00 + 1);
    } else if (kind == kFourByte) {
      cp = 0x10000 + rng() % (0x10FFFF - 0x10000 + 1);
    }
    append_utf8(out, cp);
  }
  out.resize(n, 'a');
  return out;
}

void run(benchmark::State &state, ValidateFn *fn) {
  const auto n = static_cast<std::size_t>(state.range(0));
  const auto input = make_input(n, static_cast<Kind>(state.range(1)));
  if (!fn(input) || !validate_scalar(input)) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    Bytes in = input;
    benchmark::DoNotOptimize(in);
    bool r = fn(in);
    benchmark::DoNotOptimize(r);
  }
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(n));
}

// 6 种 (n, kind) 组合，每个实现一组。
void args(benchmark::internal::Benchmark *b) {
  for (const std::int64_t n : {4096, 1 << 20}) {
    for (const std::int64_t kind : {kAscii, kMixed, kFourByte}) {
      b->Args({n, kind});
    }
  }
  b->ArgNames({"n", "kind"});
}
} // namespace

// 自己写 main：注册时要调用 cpu:: 检测，不能放在静态初始化阶段。
int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  for (const auto &impl : validate_impls()) {
    const std::string label = "validate/" + std::string(impl.name);
    auto *fn = impl.fn;
    benchmark::RegisterBenchmark(label.c_str(), [fn](benchmark::State &s) {
      run(s, fn);
    })->Apply(args);
  }
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
