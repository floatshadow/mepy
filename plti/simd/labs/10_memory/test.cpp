#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <cstring>
#include <limits>
#include <random>

using namespace simd;
using namespace simd::ch10;

namespace {
std::vector<std::uint64_t> random_u64(std::size_t n, std::uint32_t seed) {
  std::mt19937_64 rng(seed);
  std::vector<std::uint64_t> v(n);
  for (auto &x : v) {
    x = rng();
  }
  return v;
}

// 长度 0..200 覆盖 NEON 的 16 字节块、AVX-512 的 64 字节块和 256 字节一轮的展开，
// 再加几 KB 与 1 MiB 级的输入。
std::vector<std::size_t> lengths() {
  std::vector<std::size_t> v;
  for (std::size_t n = 0; n <= 200; ++n) {
    v.push_back(n);
  }
  for (const std::size_t n : {4099u, 65536u, (1u << 20) + 13u}) {
    v.push_back(n);
  }
  return v;
}

constexpr std::uint8_t sentinel = 0xA5;
constexpr std::size_t margin = 64;

// 在哨兵包围的输出中复制，检查内容与两侧哨兵。out_offset 改变输出相对 cache line 的起点。
void check_copy(const Impl<CopyFn> &impl, Bytes in, std::size_t out_offset) {
  std::vector<std::uint8_t> buf(margin + out_offset + in.size() + margin, sentinel);
  const MutableBytes out(buf.data() + margin + out_offset, in.size());
  impl.fn(in, out);
  ASSERT_TRUE(std::equal(in.begin(), in.end(), out.begin()))
      << impl.name << " n=" << in.size() << " offset=" << out_offset;
  for (std::size_t k = 0; k < margin + out_offset; ++k) {
    ASSERT_EQ(buf[k], sentinel) << impl.name << " 写到输出之前 n=" << in.size();
  }
  for (std::size_t k = margin + out_offset + in.size(); k < buf.size(); ++k) {
    ASSERT_EQ(buf[k], sentinel) << impl.name << " 写过输出末尾 n=" << in.size();
  }
}
} // namespace

TEST(Ch10, SumU64HandExamples) {
  const std::vector<std::uint64_t> small = {1, 2, 3};
  const std::vector<std::uint64_t> wrap = {std::numeric_limits<std::uint64_t>::max(), 2};
  for (const auto &impl : sum_u64_impls()) {
    EXPECT_EQ(impl.fn(small), 6u) << impl.name;
    EXPECT_EQ(impl.fn(wrap), 1u) << impl.name; // 2^64 - 1 + 2 回绕为 1
  }
}

TEST(Ch10, SumU64Lengths) {
  for (const auto &impl : sum_u64_impls()) {
    for (const std::size_t n : lengths()) {
      const auto in = random_u64(n, static_cast<std::uint32_t>(n));
      EXPECT_EQ(impl.fn(in), sum_u64_scalar(in)) << impl.name << " n=" << n;
    }
    // 全部取最大值：每个 lane 都多次回绕，检查各累加器的回绕与合并。
    const std::vector<std::uint64_t> ones(1000, std::numeric_limits<std::uint64_t>::max());
    EXPECT_EQ(impl.fn(ones), static_cast<std::uint64_t>(0) - 1000u) << impl.name;
  }
}

TEST(Ch10, CopyLengthsAndSentinels) {
  for (const auto &impl : copy_impls()) {
    for (const std::size_t n : lengths()) {
      const auto in = test::random_bytes(n, static_cast<std::uint32_t>(n));
      check_copy(impl, in, 0);
    }
  }
}

// avx512_stream 的头部长度由输出地址决定，所以输出偏移要遍历 0..63。
TEST(Ch10, CopyOutputOffsets) {
  for (const auto &impl : copy_impls()) {
    for (const std::size_t n : {0u, 1u, 63u, 64u, 65u, 127u, 128u, 129u, 200u, 1000u}) {
      const auto in = test::random_bytes(n);
      for (std::size_t offset = 0; offset < 64; ++offset) {
        check_copy(impl, in, offset);
      }
    }
  }
}

#if defined(__unix__) || defined(__APPLE__)
// 输入末端、输出末端分别紧贴不可访问页。读或写越过 n 个字节都会触发 SIGSEGV。
TEST(Ch10, GuardPage) {
  test::GuardedBuffer guard;
  for (const auto &impl : copy_impls()) {
    for (const std::size_t n : {0u, 1u, 15u, 16u, 17u, 63u, 64u, 65u, 129u, 255u, 256u, 257u}) {
      const auto data = test::random_bytes(n);
      std::copy(data.begin(), data.end(), guard.tail(n));
      std::vector<std::uint8_t> out(n);
      impl.fn(Bytes(guard.tail(n), n), out);
      EXPECT_EQ(out, data) << impl.name << " n=" << n;
      impl.fn(data, MutableBytes(guard.tail(n), n));
      EXPECT_TRUE(std::equal(data.begin(), data.end(), guard.tail(n))) << impl.name << " n=" << n;
    }
  }
  for (const auto &impl : sum_u64_impls()) {
    for (std::size_t n = 0; n <= 40; ++n) {
      auto *p = reinterpret_cast<std::uint64_t *>(guard.tail(n * sizeof(std::uint64_t)));
      for (std::size_t k = 0; k < n; ++k) {
        p[k] = k + 1;
      }
      EXPECT_EQ(impl.fn({p, n}), n * (n + 1) / 2) << impl.name << " n=" << n;
    }
  }
}
#endif

TEST(Ch10, Amdahl) {
  EXPECT_NEAR(amdahl(0.4, 4.0), 1.0 / 0.7, 1e-12);
  EXPECT_NEAR(1.0 / amdahl(0.4, 4.0), 0.7, 1e-12); // 0.6 + 0.4 / 4
  EXPECT_NEAR(amdahl(0.8, 4.0), 2.5, 1e-12);       // 0.2 + 0.8 / 4 = 0.4
  // 被加速部分无限快时，总加速受未加速的 20% 限制。
  EXPECT_DOUBLE_EQ(amdahl(0.8, std::numeric_limits<double>::infinity()), 5.0);
  EXPECT_DOUBLE_EQ(amdahl(0.0, 4.0), 1.0);
  EXPECT_DOUBLE_EQ(amdahl(1.0, 4.0), 4.0);
}

// make_cycle 是基准与练习共用的输入，先单独检查它确实是一个经过全部节点的环。
TEST(Ch10, MakeCycleVisitsEveryNodeOnce) {
  for (const std::size_t stride : {1u, 16u}) {
    const std::size_t nodes = 1000;
    const auto next = make_cycle(nodes, stride, 7);
    ASSERT_EQ(next.size(), nodes * stride);
    std::vector<bool> seen(nodes, false);
    std::size_t i = 0;
    for (std::size_t step = 0; step < nodes; ++step) {
      ASSERT_EQ(i % stride, 0u);
      ASSERT_FALSE(seen[i / stride]) << "节点重复 step=" << step;
      seen[i / stride] = true;
      i = next[i];
    }
    EXPECT_EQ(i, 0u); // 走 nodes 步回到起点
  }
}

TEST(Ch10Exercise, PointerChase) {
  test::exercise([] {
    // 手算的环：0 -> 2 -> 3 -> 1 -> 0。
    const std::vector<std::uint32_t> small = {2, 0, 3, 1};
    const std::uint32_t expected[] = {0, 2, 3, 1, 0, 2};
    for (std::size_t steps = 0; steps < 6; ++steps) {
      EXPECT_EQ(chase(small, steps), expected[steps]) << "steps=" << steps;
    }
    const std::size_t nodes = 1000;
    const auto next = make_cycle(nodes, 16, 7);
    EXPECT_EQ(chase(next, nodes), 0u);
    EXPECT_EQ(chase(next, 3 * nodes), 0u);
    std::uint32_t i = 0;
    for (std::size_t steps = 1; steps < 50; ++steps) {
      i = next[i];
      EXPECT_EQ(chase(next, steps), i) << "steps=" << steps;
    }
  });
}
