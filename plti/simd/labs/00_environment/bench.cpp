#include "count_equal.hpp"
#include <algorithm>
#include <benchmark/benchmark.h>
#include <cstdint>
#include <random>
#include <string>
#include <vector>

namespace {
constexpr std::uint32_t seed = 0x51ad;

void run(benchmark::State &state, simd::Backend backend, bool with_dispatch) {
  if (!simd::available(backend)) {
    state.SkipWithError("所选后端在当前平台不可用");
    return;
  }
  const auto n = static_cast<std::size_t>(state.range(0));
  const auto density = state.range(1);
  const auto offset = static_cast<std::size_t>(state.range(2));
  const auto chunks = static_cast<std::size_t>(state.range(3));
  // chunks=1 反复读同一缓冲；chunks>1 时轮换多个块，总工作集约为 chunks*(n+64) 字节。
  // 工作集是否超过 LLC 要对照本机缓存大小判断。
  const auto stride = n + 64;
  std::vector<std::uint8_t> data(stride * chunks);
  std::mt19937 rng(seed);
  for (auto &x : data) {
    x = rng() % 100 < static_cast<unsigned>(density) ? 0 : 1;
  }
  auto fn = simd::resolve(backend);
  const auto expected =
      static_cast<std::size_t>(std::count(data.data() + offset, data.data() + offset + n, 0));
  if (fn(data.data() + offset, n, 0) != expected) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  std::size_t chunk = 0;
  for (auto _ : state) {
    (void)_;
    const auto *p = data.data() + chunk * stride + offset;
    // 让编译器认为 p 每次都可能不同，调用不能被当作循环不变量提出循环。
    benchmark::DoNotOptimize(p);
    auto result = with_dispatch ? simd::count_equal(p, n, 0, backend) : fn(p, n, 0);
    // 结果被视为已使用，调用不能被当作死代码删除。
    benchmark::DoNotOptimize(result);
    benchmark::ClobberMemory();
    if (++chunk == chunks) {
      chunk = 0;
    }
  }
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(n));
  state.counters["working_set_bytes"] = static_cast<double>(data.size());
  std::string scope = "seed=" + std::to_string(seed) + "; 计时含函数调用";
  if (with_dispatch) {
    scope += "与每次调用的 resolve";
  }
  if (chunks > 1) {
    scope += "，轮换 " + std::to_string(chunks) + " 块";
  }
  state.SetLabel(scope);
}

// 各后端共用的配置。16 与 64 字节接近一个块，4096 字节留在 L1d，1 MiB 留在 L2
// （本机每核 L1d 48 KiB、L2 2 MiB）。density=0 对照命中率，offset=1 对照非对齐读。
void kernel_args(benchmark::internal::Benchmark *b) {
  b->ArgNames({"n", "density", "offset", "chunks"});
  for (const auto n : {16, 64, 4096, 1 << 20}) {
    b->Args({n, 50, 0, 1});
  }
  b->Args({4096, 0, 0, 1});
  b->Args({4096, 50, 1, 1});
  // 256 块 * (1 MiB + 64)，约 256 MiB 工作集，大于本机每路 45 MiB 的 LLC。
  b->Args({1 << 20, 50, 0, 256});
}

// 分派开销只在短输入上可见，长输入时被 kernel 时间淹没。
void dispatch_args(benchmark::internal::Benchmark *b) {
  b->ArgNames({"n", "density", "offset", "chunks"});
  for (const auto n : {16, 64, 4096}) {
    b->Args({n, 50, 0, 1});
  }
}
} // namespace

int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  for (auto b : {simd::Backend::scalar, simd::Backend::autovec, simd::Backend::avx512,
                 simd::Backend::neon}) {
    // 不可用后端不注册，避免生成看似有效的计时。
    if (simd::available(b)) {
      const auto label = std::string("count/") + std::string(simd::name(b));
      benchmark::RegisterBenchmark(label.c_str(), [b](auto &s) {
        run(s, b, false);
      })->Apply(kernel_args);
    }
  }
  benchmark::RegisterBenchmark("count/dispatch", [](auto &s) {
    run(s, simd::Backend::automatic, true);
  })->Apply(dispatch_args);
  benchmark::AddCustomContext("seed", std::to_string(seed));
  benchmark::AddCustomContext("selected_backend", std::string(simd::name(simd::best_backend())));
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
