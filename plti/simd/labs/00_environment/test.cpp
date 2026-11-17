#include "count_equal.hpp"
#include <algorithm>
#include <array>
#include <gtest/gtest.h>
#include <random>
#include <stdexcept>
#include <vector>

// 参数化测试的完整名形如 Backends/Ch00.LengthsOffsetsAndDistributions/avx512。
class Ch00 : public testing::TestWithParam<simd::Backend> {};

// 与 std::count 做差分测试：长度 0..129 跨过 16 与 64 字节块边界的前后，
// 偏移 0..63 覆盖所有相对 cache line 的起点，三种分布各取四个 needle。
TEST_P(Ch00, LengthsOffsetsAndDistributions) {
  const auto backend = GetParam();
  if (!simd::available(backend)) {
    GTEST_SKIP() << "当前平台未提供此后端";
  }
  const auto count = simd::resolve(backend);
  EXPECT_EQ(count(nullptr, 0, 0), 0u);
  std::mt19937 rng(0x51ad);
  std::vector<std::size_t> lengths;
  for (std::size_t n = 0; n <= 129; ++n) {
    lengths.push_back(n);
  }
  lengths.insert(lengths.end(), {255, 256, 257, 4096, 65537});
  for (auto n : lengths) {
    for (std::size_t offset = 0; offset < 64; ++offset) {
      std::vector<std::uint8_t> storage(n + 64);
      auto *p = storage.data() + offset;
      for (unsigned distribution = 0; distribution < 3; ++distribution) {
        for (std::size_t i = 0; i < n; ++i) {
          p[i] = distribution == 0 ? 0 : distribution == 1 ? 255 : rng() % 256;
        }
        for (const auto needle : {0, 127, 128, 255}) {
          SCOPED_TRACE(testing::Message() << "n=" << n << " offset=" << offset << " distribution="
                                          << distribution << " needle=" << needle);
          const auto expected = static_cast<std::size_t>(std::count(p, p + n, needle));
          EXPECT_EQ(count(p, n, needle), expected);
        }
      }
    }
  }
}

TEST_P(Ch00, AllByteValuesAndExactSizeObjects) {
  if (!simd::available(GetParam())) {
    GTEST_SKIP() << "当前平台未提供此后端";
  }
  const auto count = simd::resolve(GetParam());
  // input 恰好 n 字节。越过末尾读取在 ASan 构建中报告为 heap-buffer-overflow。
  for (std::size_t n = 1; n <= 129; ++n) {
    std::vector<std::uint8_t> input(n);
    for (unsigned value = 0; value < 256; ++value) {
      std::fill(input.begin(), input.end(), value);
      EXPECT_EQ(count(input.data(), n, value), n);
      EXPECT_EQ(count(input.data(), n, static_cast<std::uint8_t>(value + 1)), 0u);
    }
  }
}

INSTANTIATE_TEST_SUITE_P(Backends, Ch00,
                         testing::Values(simd::Backend::automatic, simd::Backend::scalar,
                                         simd::Backend::autovec, simd::Backend::avx512,
                                         simd::Backend::neon),
                         [](const auto &info) { return std::string(simd::name(info.param)); });

TEST(Ch00Dispatch, ForcedUnavailableBackendIsRejected) {
  for (auto b : {simd::Backend::avx512, simd::Backend::neon}) {
    if (!simd::available(b)) {
      EXPECT_THROW(simd::resolve(b), std::invalid_argument);
    }
  }
  // 显式构造未知枚举值，检查 API 的错误分支。
  // NOLINTNEXTLINE(clang-analyzer-optin.core.EnumCastOutOfRange)
  EXPECT_THROW(simd::resolve(static_cast<simd::Backend>(99)), std::invalid_argument);
}
TEST(Ch00Dispatch, AutomaticUsesAvailableImplementation) {
  EXPECT_TRUE(simd::available(simd::best_backend()));
  EXPECT_EQ(simd::resolve(), simd::resolve(simd::best_backend()));
  const std::array<std::uint8_t, 3> input{7, 0, 7};
  EXPECT_EQ(simd::count_equal(input.data(), input.size(), 7), 2u);
}
