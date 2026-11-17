// 第 10 章基准：同一 kernel 在不同工作集下的吞吐量，早退搜索的实际扫描量，短调用的 ns/调用。
#include "00_environment/count_equal.hpp"
#include "02_masks/kernels.hpp"
#include "kernels.hpp"
#include <algorithm>
#include <array>
#include <benchmark/benchmark.h>
#include <random>
#include <string>

namespace {
using namespace simd;
using benchmark::Counter;

constexpr std::uint32_t seed = 0x51ad;
constexpr std::int64_t KiB = 1024;
constexpr std::int64_t MiB = 1024 * KiB;

// 本机每核 L1d 48 KiB、L2 2 MiB，每路 LLC 45 MiB。16 KiB 在 L1d 内，256 KiB 在 L2 内，
// 4 MiB 在 LLC 内，64 MiB 与 512 MiB 超过 LLC。换一台机器要按它的缓存大小调整。
// 第二个参数是缓冲区起点相对 64 字节对齐的偏移，默认 0。
void working_set_args(benchmark::internal::Benchmark *b) {
  b->ArgNames({"bytes", "offset"});
  for (const std::int64_t ws : {16 * KiB, 256 * KiB, 4 * MiB, 64 * MiB, 512 * MiB}) {
    b->Args({ws, 0});
  }
}

// 起点位于 64 字节对齐处之后 offset 字节的缓冲区。malloc 只保证 16 字节对齐，
// 不加控制时 64 字节的 load 可能每次都跨越两条 cache line，而且跨不跨取决于分配器。
template <class T> class Buffer {
public:
  Buffer(std::size_t count, std::size_t offset)
      : storage_(count + (64 + offset) / sizeof(T) + 1) {
    const auto addr = reinterpret_cast<std::uintptr_t>(storage_.data());
    const std::size_t skip = ((64 - addr % 64) % 64 + offset) / sizeof(T);
    view_ = std::span<T>(storage_.data() + skip, count);
    // 内容不影响 sum_u64 与 copy 的执行路径，用便宜的确定性序列代替随机数，大缓冲的准备更快。
    // 这一遍写入与 vector 的值初始化一样在计时前触发缺页。
    for (std::size_t i = 0; i < count; ++i) {
      view_[i] = static_cast<T>(i * 0x9E3779B97F4A7C15u + seed);
    }
  }
  std::span<T> view() { return view_; }

private:
  std::vector<T> storage_;
  std::span<T> view_;
};

// 每次迭代把整个缓冲区扫一遍。缓冲区装得进某级缓存时，第二次迭代起读取来自该级缓存。
// 大于 LLC 时，每一遍都把上一遍读入的 cache line 挤出去，读取来自内存。
void bench_sum(benchmark::State &state, ch10::SumFn *fn) {
  const auto bytes = static_cast<std::size_t>(state.range(0));
  const auto offset = static_cast<std::size_t>(state.range(1));
  Buffer<std::uint64_t> buffer(bytes / sizeof(std::uint64_t), offset);
  const std::span<const std::uint64_t> data = buffer.view();
  if (fn(data) != ch10::sum_u64_scalar(data)) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    std::span<const std::uint64_t> in = data;
    benchmark::DoNotOptimize(in);
    auto r = fn(in);
    benchmark::DoNotOptimize(r);
  }
  state.SetBytesProcessed(state.iterations() * static_cast<std::int64_t>(bytes));
}

// 工作集是输入加输出，即 2 * bytes。
void bench_copy(benchmark::State &state, ch10::CopyFn *fn) {
  const auto bytes = static_cast<std::size_t>(state.range(0));
  const auto offset = static_cast<std::size_t>(state.range(1));
  Buffer<std::uint8_t> input(bytes, offset);
  Buffer<std::uint8_t> output(bytes, offset);
  const Bytes in = input.view();
  const MutableBytes out = output.view();
  std::fill(out.begin(), out.end(), 0);
  fn(in, out);
  if (!std::equal(in.begin(), in.end(), out.begin())) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  for (auto _ : state) {
    (void)_;
    fn(in, out);
    benchmark::DoNotOptimize(out.data());
    benchmark::ClobberMemory();
  }
  const auto done = state.iterations() * static_cast<std::int64_t>(bytes);
  // bytes_per_second 按输入字节计。rw_per_second 按读写总字节（输入 + 输出）计。
  state.SetBytesProcessed(done);
  state.counters["rw_per_second"] = Counter(2.0 * static_cast<double>(done), Counter::kIsRate);
}

const std::array<std::uint8_t, 4> needles = {',', ';', '\n', '"'};
constexpr std::int64_t miss = -1;
constexpr std::size_t find_bytes = 16 * KiB;

void bench_find(benchmark::State &state, ch02::FindFirstFn *fn) {
  const std::int64_t hit = state.range(0);
  // 背景字节取 'a'..'z'，不含任何 needle；hit >= 0 时只在该位置放一个命中。
  Buffer<std::uint8_t> buffer(find_bytes, 0);
  const MutableBytes input = buffer.view();
  std::mt19937 rng(seed);
  for (auto &x : input) {
    x = static_cast<std::uint8_t>('a' + rng() % 26);
  }
  const std::size_t expected = hit == miss ? find_bytes : static_cast<std::size_t>(hit);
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
  // 契约要求检查的字节数：命中位置及其之前的字节，不命中时为全长。
  const double scanned = hit == miss ? find_bytes : static_cast<double>(hit) + 1;
  const auto iters = static_cast<double>(state.iterations());
  state.counters["scanned_bytes"] = scanned;
  state.counters["scanned_per_second"] = Counter(iters * scanned, Counter::kIsRate);
  // 错误口径，只作对照：拿缓冲区全长除时间。
  state.counters["buffer_per_second"] = Counter(iters * find_bytes, Counter::kIsRate);
}

// 短调用只报 ns/调用，不设 SetBytesProcessed。
void bench_count(benchmark::State &state, CountEqual fn) {
  const auto n = static_cast<std::size_t>(state.range(0));
  Buffer<std::uint8_t> buffer(n, 0);
  const MutableBytes data = buffer.view();
  std::mt19937 rng(seed);
  for (auto &x : data) {
    x = rng() % 2 == 0 ? 0 : 1;
  }
  for (auto _ : state) {
    (void)_;
    const std::uint8_t *p = data.data();
    benchmark::DoNotOptimize(p);
    auto r = fn(p, n, 0);
    benchmark::DoNotOptimize(r);
  }
}

// 练习 pointer_chase 的基准。每个节点独占一条 64 字节 cache line，每次迭代沿环走一整圈，
// 至少 65536 步，所以每次迭代访问工作集中的全部 cache line。
void bench_chase(benchmark::State &state) {
  const auto bytes = static_cast<std::size_t>(state.range(0));
  constexpr std::size_t stride = 64 / sizeof(std::uint32_t);
  const std::size_t nodes = bytes / 64;
  const auto next = ch10::make_cycle(nodes, stride, seed);
  const std::size_t steps = std::max<std::size_t>(nodes, 65536) / nodes * nodes;
  try {
    if (ch10::chase(next, nodes) != 0) {
      state.SkipWithError("基准前正确性检查失败");
      return;
    }
  } catch (const Todo &) {
    state.SkipWithError("练习 pointer_chase 未完成");
    return;
  }
  for (auto _ : state) {
    (void)_;
    auto r = ch10::chase(next, steps);
    benchmark::DoNotOptimize(r);
  }
  // kInvert 把"每秒步数"倒过来，显示为每步秒数。
  state.counters["time_per_step"] = Counter(
      static_cast<double>(state.iterations()) * static_cast<double>(steps),
      Counter::kIsRate | Counter::kInvert);
}
} // namespace

// 自己写 main：注册时要调用 cpu:: 检测，不能放在静态初始化阶段。
int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  for (const auto &impl : ch10::sum_u64_impls()) {
    auto *fn = impl.fn;
    const std::string label = "sum_u64/" + std::string(impl.name);
    benchmark::RegisterBenchmark(label.c_str(), [fn](auto &s) {
      bench_sum(s, fn);
    })->Apply(working_set_args)->Args({16 * KiB, 16});
  }
  for (const auto &impl : ch10::copy_impls()) {
    auto *fn = impl.fn;
    const std::string label = "copy/" + std::string(impl.name);
    benchmark::RegisterBenchmark(label.c_str(), [fn](auto &s) {
      bench_copy(s, fn);
    })->Apply(working_set_args);
  }
  // 早退搜索与短调用只测本机最快的一个实现。
  const auto finds = ch02::find_first_of_impls();
  const auto &find = finds.size() > 1 ? finds[1] : finds[0];
  auto *find_fn = find.fn;
  const std::string find_label = "find_first_of/" + std::string(find.name);
  benchmark::RegisterBenchmark(find_label.c_str(), [find_fn](auto &s) {
    bench_find(s, find_fn);
  })->ArgName("hit")->Arg(64)->Arg(4096)->Arg(miss);
  const Backend best = best_backend();
  const std::string count_label = "count_equal/" + std::string(name(best));
  benchmark::RegisterBenchmark(count_label.c_str(), [best](auto &s) {
    bench_count(s, resolve(best));
  })->ArgName("n")->Arg(16)->Arg(64);
  benchmark::RegisterBenchmark("chase", bench_chase)->Apply(working_set_args);
  benchmark::AddCustomContext("seed", std::to_string(seed));
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
