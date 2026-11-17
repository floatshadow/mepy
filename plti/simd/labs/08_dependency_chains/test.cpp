#include "kernels.hpp"
#include "simd/testing.hpp"
#include <bit>
#include <cstring>
#include <random>

using namespace simd;
using namespace simd::ch08;

namespace {
// -8..7 的整数值 float。n 个元素的任意部分和绝对值不超过 8n，n < 2^21 时每次加法都精确。
std::vector<float> integer_floats(std::size_t n, std::uint32_t seed = 0x51ad) {
  std::mt19937 rng(seed);
  std::vector<float> v(n);
  for (auto &x : v) {
    x = static_cast<float>(static_cast<int>(rng() % 16) - 8);
  }
  return v;
}

// 逐位比较，区分 +0 与 -0，也不把两个 NaN 当作不等。
std::uint32_t bits(float x) { return std::bit_cast<std::uint32_t>(x); }
} // namespace

// 手算例子：0 + 1 + ... + 39 = 780。40 个元素覆盖两个整向量加 8 个尾部元素（AVX-512）。
TEST(Ch08, SumHandExample) {
  std::vector<float> in(40);
  for (std::size_t i = 0; i < in.size(); ++i) {
    in[i] = static_cast<float>(i);
  }
  for (const auto &impl : sum_impls()) {
    EXPECT_EQ(impl.fn(in), 780.0f) << impl.name;
  }
}

// 长度 0..300 覆盖：空输入、只有尾部、K=16 的一整轮（256 个 float）前后，以及各种剩余整向量数。
TEST(Ch08, SumShortLengthsBitExact) {
  const auto data = integer_floats(300);
  for (const auto &impl : sum_impls()) {
    for (std::size_t n = 0; n <= data.size(); ++n) {
      const std::span<const float> in(data.data(), n);
      EXPECT_EQ(bits(impl.fn(in)), bits(sum_scalar(in))) << impl.name << " n=" << n;
    }
  }
}

TEST(Ch08, SumLongInputsBitExact) {
  for (const std::size_t n : {4096u, 4099u, 65536u, 65536u + 13u, 100003u}) {
    const auto in = integer_floats(n, static_cast<std::uint32_t>(n));
    const float expected = sum_scalar(in);
    for (const auto &impl : sum_impls()) {
      EXPECT_EQ(bits(impl.fn(in)), bits(expected)) << impl.name << " n=" << n;
    }
  }
}

// 非整数输入下加法顺序会改变结果。2^23 附近 float 的间距是 1，
// (2^23 + 0.5) 恰在 2^23 与 2^23 + 1 正中，平局取偶数尾数得 2^23。再加 0.5 同理。
// 先把两个 0.5 相加得 1，再加到 2^23 上则精确得到 2^23 + 1。
TEST(Ch08, FloatOrderChangesResult) {
  const std::vector<float> in = {8388608.0f, 0.5f, 0.5f};
  EXPECT_EQ(sum_scalar(in), 8388608.0f);
  const float paired = in[0] + (in[1] + in[2]);
  EXPECT_EQ(paired, 8388609.0f);
  EXPECT_NE(sum_scalar(in), paired);
}

// 整数值但部分和超过 2^24 时前提不成立。[2^24, 1, 1, ..., 1]（共 32 个元素）：
// 标量顺序中 2^24 + 1 是平局，取偶得 2^24，之后每加一个 1 都被舍掉。
// 向量实现把多数 1 先在别的 lane 里相加，所以结果不同（avx512_1 得 2^24 + 30）。
TEST(Ch08, PreconditionViolatedChangesResult) {
  std::vector<float> in(32, 1.0f);
  in[0] = 16777216.0f;
  const float reference = sum_scalar(in);
  EXPECT_EQ(reference, 16777216.0f);
  for (const auto &impl : sum_impls()) {
    if (impl.name == "avx512_1") {
      EXPECT_EQ(impl.fn(in), 16777246.0f);
    }
    if (impl.name != "scalar") {
      EXPECT_NE(impl.fn(in), reference) << impl.name;
    }
  }
}

#if defined(__unix__) || defined(__APPLE__)
// 各实现只读 [0, n)。把输入贴在保护页前，越过末尾读一个 float 就会 SIGSEGV。
TEST(Ch08, SumNoOverreadAtPageEnd) {
  test::GuardedBuffer guard;
  const auto data = integer_floats(300, 7);
  for (const auto &impl : sum_impls()) {
    for (std::size_t n = 0; n <= data.size(); ++n) {
      float *p = reinterpret_cast<float *>(guard.tail(n * sizeof(float)));
      std::memcpy(p, data.data(), n * sizeof(float));
      const std::span<const float> in(p, n);
      EXPECT_EQ(bits(impl.fn(in)), bits(sum_scalar(in))) << impl.name << " n=" << n;
    }
  }
}
#endif

TEST(Ch08Exercise, DotChains) {
  test::exercise([] {
    // 手算：1*4 + 2*5 + 3*6 = 32。
    const std::vector<float> a3 = {1, 2, 3}, b3 = {4, 5, 6};
    EXPECT_EQ(dot_scalar(a3, b3), 32.0f);
    // 乘积绝对值不超过 64，n <= 65541 时部分和小于 2^22，每步精确。
    const auto a = integer_floats(65541, 1), b = integer_floats(65541, 2);
    for (const auto &impl : dot_impls()) {
      for (const std::size_t n : {0u, 1u, 15u, 16u, 17u, 63u, 64u, 127u, 128u, 129u, 300u, 4099u,
                                  65541u}) {
        const std::span<const float> x(a.data(), n), y(b.data(), n);
        EXPECT_EQ(bits(impl.fn(x, y)), bits(dot_scalar(x, y))) << impl.name << " n=" << n;
      }
    }
  });
}

TEST(Ch08Exercise, LcgChains) {
  test::exercise([] {
    // 手算：一步之后 x = seed * kLcgMul + kLcgAdd。seed = 0 时第 0 条链得 kLcgAdd，
    // 第 1 条链从 1 出发得 kLcgMul + kLcgAdd。steps = 0 时返回各种子的异或：5 ^ 6 = 3。
    EXPECT_EQ(lcg_chains_1(0, 1), kLcgAdd);
    EXPECT_EQ(lcg_chains_2(0, 1), kLcgAdd ^ (kLcgMul + kLcgAdd));
    EXPECT_EQ(lcg_chains_2(5, 0), 3u);
    const std::pair<LcgFn *, int> fns[] = {
        {lcg_chains_1, 1}, {lcg_chains_2, 2}, {lcg_chains_4, 4}, {lcg_chains_8, 8}};
    for (const auto &[fn, chains] : fns) {
      for (const std::size_t steps : {0u, 1u, 2u, 7u, 1000u}) {
        std::uint64_t expected = 0;
        for (int k = 0; k < chains; ++k) {
          std::uint64_t x = 12345 + static_cast<std::uint64_t>(k);
          for (std::size_t s = 0; s < steps; ++s) {
            x = x * kLcgMul + kLcgAdd;
          }
          expected ^= x;
        }
        EXPECT_EQ(fn(12345, steps), expected) << "K=" << chains << " steps=" << steps;
      }
    }
  });
}
