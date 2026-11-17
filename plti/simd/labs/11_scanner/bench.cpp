// tokenize_scalar 与 tokenize_fast 在四种输入上的吞吐量。四种输入长度相同（1 << 16），
// 区别在于普通区间的长度：长标识符、长字符串、转义密集的字符串、短 token。
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <random>
#include <string>

namespace {
using namespace simd;
using namespace simd::ch11;

constexpr std::size_t length = 1 << 16;

enum Input : int { long_ident, long_string, escape_string, short_tokens };
const char *const input_names[] = {"long_ident", "long_string", "escape_string", "short_tokens"};

// 逐段生成，直到再加一段会超过 length，最后用空格补足。
std::vector<std::uint8_t> make_input(Input kind) {
  std::mt19937 rng(0x11);
  auto below = [&](std::uint32_t k) { return static_cast<std::uint32_t>(rng() % k); };
  std::vector<std::uint8_t> out;
  std::string piece;
  while (true) {
    piece.clear();
    switch (kind) {
    case long_ident: // 150..249 字节的标识符，以 ", " 分隔
      piece += static_cast<char>('a' + below(26));
      for (std::uint32_t j = 1 + below(100); j < 250; ++j) {
        piece += "abcXYZ_019"[below(10)];
      }
      piece += ", ";
      break;
    case long_string: // 约 500 字节的字符串，约 1% 的内容字节属于转义
    case escape_string: { // 转义对占内容字节的约 70%
      const std::uint32_t escape_per_mille = kind == long_string ? 5 : 538;
      piece += '"';
      while (piece.size() < 500) {
        if (below(1000) < escape_per_mille) {
          piece += "\\\"";
        } else {
          piece += static_cast<char>('a' + below(26));
        }
      }
      piece += "\";\n";
      break;
    }
    case short_tokens: // 1..3 字节的 token，例如 f(a1,2);
      piece += "ab_"[below(3)];
      if (below(2)) {
        piece += "a1"[below(2)];
      }
      piece += '(';
      piece += static_cast<char>('0' + below(10));
      piece += ',';
      piece += "xyz"[below(3)];
      piece += ");";
      piece += below(4) ? " " : "\n";
      break;
    }
    if (out.size() + piece.size() > length) {
      break;
    }
    out.insert(out.end(), piece.begin(), piece.end());
  }
  out.resize(length, ' ');
  return out;
}

// 字符串内容中普通字节（不属于转义对）的比例，只对字符串输入有意义。
double ordinary_fraction(const std::vector<std::uint8_t> &in) {
  std::size_t inside = 0, ordinary = 0;
  bool in_string = false;
  for (std::size_t i = 0; i < in.size(); ++i) {
    if (!in_string) {
      in_string = in[i] == '"';
      continue;
    }
    if (in[i] == '"') {
      in_string = false;
    } else if (in[i] == '\\') {
      inside += 2;
      ++i;
    } else {
      ++inside;
      ++ordinary;
    }
  }
  return inside == 0 ? 0.0 : static_cast<double>(ordinary) / static_cast<double>(inside);
}

template <class F> void run(benchmark::State &state, Input kind, F tokenize) {
  const auto input = make_input(kind);
  const auto expected = tokenize_scalar(input);
  if (tokenize(input) != expected) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    Bytes in = input;
    benchmark::DoNotOptimize(in);
    auto tokens = tokenize(in);
    benchmark::DoNotOptimize(tokens.data());
  }
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(input.size()));
  state.counters["tokens"] = static_cast<double>(expected.size());
  state.counters["ordinary"] = ordinary_fraction(input);
}
} // namespace

// 自己写 main：注册时要调用 cpu:: 检测，不能放在静态初始化阶段。
int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  const NamedSkippers best = skippers_impls().back();
  for (const Input kind : {long_ident, long_string, escape_string, short_tokens}) {
    const std::string name = input_names[kind];
    benchmark::RegisterBenchmark(("scalar/" + name).c_str(), [kind](benchmark::State &s) {
      run(s, kind, [](Bytes in) { return tokenize_scalar(in); });
    });
    benchmark::RegisterBenchmark(("fast_" + std::string(best.name) + "/" + name).c_str(),
                                 [kind, best](benchmark::State &s) {
                                   run(s, kind, [best](Bytes in) {
                                     return tokenize_fast(in, best.skip);
                                   });
                                 });
  }
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
