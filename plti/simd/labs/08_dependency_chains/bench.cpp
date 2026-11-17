// 累加器个数 K 与输入长度对求和吞吐量的影响。items_per_second 是每秒处理的元素数，
// cyc/elem 是每个元素花费的核心周期数（Linux 上用 perf_event_open 读取）。
#include "kernels.hpp"
#include <benchmark/benchmark.h>
#include <bit>
#include <random>
#include <string>
#if defined(__x86_64__)
#include <immintrin.h>
#endif
#if defined(__linux__)
#include <linux/perf_event.h>
#include <sys/syscall.h>
#include <unistd.h>
#endif

namespace {
using namespace simd;
using namespace simd::ch08;

// 本线程在用户态的核心周期数。rdtsc 读的 TSC 按固定的标称频率计数，而核心频率随睿频与负载变化，
// 两者之比不是常数，所以不用 TSC 换算周期。打不开计数器时（非 Linux、权限不足）ok() 为 false。
class CycleCounter {
public:
  CycleCounter() {
#if defined(__linux__)
    perf_event_attr attr{};
    attr.type = PERF_TYPE_HARDWARE;
    attr.size = sizeof(attr);
    attr.config = PERF_COUNT_HW_CPU_CYCLES;
    attr.exclude_kernel = 1;
    attr.exclude_hv = 1;
    fd_ = static_cast<int>(syscall(SYS_perf_event_open, &attr, 0, -1, -1, 0));
#endif
  }
  CycleCounter(const CycleCounter &) = delete;
  CycleCounter &operator=(const CycleCounter &) = delete;
  ~CycleCounter() {
#if defined(__linux__)
    if (fd_ >= 0) {
      close(fd_);
    }
#endif
  }
  bool ok() const { return fd_ >= 0; }
  std::uint64_t read() const {
    std::uint64_t v = 0;
#if defined(__linux__)
    if (fd_ < 0 || ::read(fd_, &v, sizeof(v)) != sizeof(v)) {
      return 0;
    }
#endif
    return v;
  }

private:
  int fd_ = -1;
};

// 0..15 的整数值 float：n <= 2^16 时总和小于 2^20，各种加法顺序的结果都精确相同。
// 数据从 64 字节对齐的地址再偏移 offset 个 float 开始，offset = 0 时每个 512 位 load 恰好读一条
// cache line。
class Input {
public:
  Input(std::size_t n, std::size_t offset, std::uint32_t seed) : storage_(n + offset + 16) {
    const auto addr = reinterpret_cast<std::uintptr_t>(storage_.data());
    const std::size_t skip = ((64 - addr % 64) % 64) / sizeof(float);
    std::mt19937 rng(seed);
    float *p = storage_.data() + skip + offset;
    for (std::size_t i = 0; i < n; ++i) {
      p[i] = static_cast<float>(rng() % 16);
    }
    view_ = {p, n};
  }
  std::span<const float> view() const { return view_; }

private:
  std::vector<float> storage_;
  std::span<const float> view_;
};

// 运行计时循环，并按 elements 个元素/轮报告吞吐量与每元素周期数。
template <class Body>
void timed_loop(benchmark::State &state, std::int64_t elements, Body body) {
  const CycleCounter cycles;
  const std::uint64_t start = cycles.read();
  for (auto _ : state) {
    (void)_;
    body();
  }
  const std::uint64_t stop = cycles.read();
  state.SetItemsProcessed(state.iterations() * elements);
  if (cycles.ok()) {
    state.counters["cyc/elem"] = static_cast<double>(stop - start) /
                                 static_cast<double>(state.iterations() * elements);
  }
}

// 返回运行时恒为 0、但编译器不知道其值的数。
std::size_t opaque_zero() {
  std::size_t zero = 0;
  benchmark::DoNotOptimize(zero);
  return zero;
}

// serial = 1 时，下一轮的输入地址加上 (上一轮结果的位 & zero)。这个偏移恒为 0，
// 但 CPU 必须等上一轮的和算出来才能计算地址，相邻两次调用因此不能在乱序窗口中重叠，
// 测得的是一次调用从开始到结果可用的时间。serial = 0 时相邻调用互相独立。
void run_sum(benchmark::State &state, SumFn *fn) {
  const auto n = static_cast<std::size_t>(state.range(0));
  const Input input(n, static_cast<std::size_t>(state.range(1)), 0x51ad);
  if (fn(input.view()) != sum_scalar(input.view())) {
    state.SkipWithError("基准前正确性检查失败");
    return;
  }
  const float *base = input.view().data();
  if (state.range(2) == 0) {
    timed_loop(state, state.range(0), [&] {
      std::span<const float> in(base, n);
      benchmark::DoNotOptimize(in);
      float r = fn(in);
      benchmark::DoNotOptimize(r);
    });
    return;
  }
  const std::size_t mask = opaque_zero();
  float r = 0.0f;
  timed_loop(state, state.range(0), [&] {
    const std::size_t offset = std::bit_cast<std::uint32_t>(r) & mask;
    std::span<const float> in(base + offset, n);
    benchmark::DoNotOptimize(in);
    r = fn(in);
    benchmark::DoNotOptimize(r);
  });
}

void run_dot(benchmark::State &state, DotFn *fn) {
  const auto n = static_cast<std::size_t>(state.range(0));
  const Input a(n, 0, 1), b(n, 0, 2);
  try {
    if (fn(a.view(), b.view()) != dot_scalar(a.view(), b.view())) {
      state.SkipWithError("基准前正确性检查失败");
      return;
    }
  } catch (const Todo &) {
    state.SkipWithError("练习 dot_chains 未完成");
    return;
  }
  const std::size_t mask = opaque_zero();
  float r = 0.0f;
  timed_loop(state, state.range(0), [&] {
    const std::size_t offset = std::bit_cast<std::uint32_t>(r) & mask;
    std::span<const float> x(a.view().data() + offset, n), y = b.view();
    benchmark::DoNotOptimize(x);
    benchmark::DoNotOptimize(y);
    r = fn(x, y);
    benchmark::DoNotOptimize(r);
  });
}

// 总步数固定为 total，K 条链各走 total / K 步，不同 K 的工作量相同。cyc/elem 此处是每步周期数。
// 下一轮的种子就是上一轮的结果，相邻调用串行。
void run_lcg(benchmark::State &state, LcgFn *fn, int chains) {
  const std::size_t steps =
      static_cast<std::size_t>(state.range(0)) / static_cast<std::size_t>(chains);
  try {
    benchmark::DoNotOptimize(fn(1, 1));
  } catch (const Todo &) {
    state.SkipWithError("练习 u64_chain 未完成");
    return;
  }
  std::uint64_t seed = 1;
  timed_loop(state, state.range(0), [&] {
    seed = fn(seed, steps);
    benchmark::DoNotOptimize(seed);
  });
}

#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
// 延迟探针：rounds * 10 条首尾相接的 vaddps zmm，每条读上一条的结果。cyc/elem 此处是每条加法的周期数。
// vaddps_chain_busy 在链上每条加法旁插入两条与链无关的 vpsllq zmm，占用端口 0（8.4 节）。
#define SIMD_REP10(x) x x x x x x x x x x
__attribute__((target("avx512f"))) float vaddps_chain(std::size_t rounds) {
  __m512 acc = _mm512_setzero_ps();
  const __m512 x = _mm512_setzero_ps();
  for (std::size_t r = 0; r < rounds; ++r) {
    asm volatile(SIMD_REP10("vaddps %1, %0, %0\n\t") : "+v"(acc) : "v"(x));
  }
  return _mm512_cvtss_f32(acc);
}

__attribute__((target("avx512f"))) float vaddps_chain_busy(std::size_t rounds) {
  __m512 acc = _mm512_setzero_ps();
  const __m512 x = _mm512_setzero_ps();
  __m512 t0, t1;
  for (std::size_t r = 0; r < rounds; ++r) {
    asm volatile(SIMD_REP10("vaddps %3, %0, %0\n\tvpsllq $1, %3, %1\n\tvpsllq $1, %3, %2\n\t")
                 : "+v"(acc), "=&v"(t0), "=&v"(t1)
                 : "v"(x));
  }
  return _mm512_cvtss_f32(acc);
}
#undef SIMD_REP10

void run_probe(benchmark::State &state, float (*probe)(std::size_t)) {
  constexpr std::size_t rounds = 1000;
  timed_loop(state, rounds * 10, [&] {
    float r = probe(rounds);
    benchmark::DoNotOptimize(r);
  });
}
#endif
} // namespace

// 自己写 main：注册时要调用 cpu:: 检测，不能放在静态初始化阶段。
// x86 上共 33 个组合：sum 7 种实现 × 3 种长度，sum 的两个对照，延迟探针 2 个，dot 与 lcg 各 4 个。
int main(int argc, char **argv) {
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) {
    return 1;
  }
  for (const auto &impl : sum_impls()) {
    const std::string label = "sum/" + std::string(impl.name);
    auto *fn = impl.fn;
    auto *b = benchmark::RegisterBenchmark(label.c_str(),
                                           [fn](benchmark::State &s) { run_sum(s, fn); });
    b->ArgNames({"n", "offset", "serial"});
    b->Args({64, 0, 1})->Args({4096, 0, 1})->Args({1 << 16, 0, 1});
    if (impl.name == "avx512_1") {
      // 对照：相邻调用互相独立，乱序执行可以让下一次调用与本次的依赖链重叠。
      b->Args({4096, 0, 0});
    }
    if (impl.name == "avx512_8") {
      // 对照：offset = 1 时每个 512 位 load 都跨两条 cache line。
      b->Args({4096, 1, 1});
    }
  }
  for (const auto &impl : dot_impls()) {
    if (impl.name == "scalar") {
      continue;
    }
    const std::string label = "dot/" + std::string(impl.name);
    auto *fn = impl.fn;
    benchmark::RegisterBenchmark(label.c_str(), [fn](benchmark::State &s) { run_dot(s, fn); })
        ->ArgName("n")
        ->Arg(4096);
  }
  const std::pair<LcgFn *, int> lcgs[] = {
      {lcg_chains_1, 1}, {lcg_chains_2, 2}, {lcg_chains_4, 4}, {lcg_chains_8, 8}};
  for (const auto &[fn, chains] : lcgs) {
    const std::string label = "lcg/" + std::to_string(chains);
    benchmark::RegisterBenchmark(label.c_str(), [fn, chains](benchmark::State &s) {
      run_lcg(s, fn, chains);
    })->ArgName("total")->Arg(8192);
  }
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    benchmark::RegisterBenchmark("probe/vaddps_chain",
                                 [](benchmark::State &s) { run_probe(s, vaddps_chain); });
    benchmark::RegisterBenchmark("probe/vaddps_chain_busy",
                                 [](benchmark::State &s) { run_probe(s, vaddps_chain_busy); });
  }
#endif
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
}
