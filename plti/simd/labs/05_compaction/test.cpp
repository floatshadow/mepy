#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <bit>
#include <cstring>

using namespace simd;
using namespace simd::ch05;

namespace {
std::vector<std::uint8_t> reference_filter(Bytes in, std::uint8_t threshold) {
  std::vector<std::uint8_t> r;
  for (const std::uint8_t x : in) {
    if (x >= threshold) {
      r.push_back(x);
    }
  }
  return r;
}

// 64 字节输入，阈值 128。第 q 个 16 字节段的选择位是 m ^ mix[q]：m 取遍 0..65535 时
// 每段都取遍全部 65536 种选择，四段的计数又各不相同，后续块的输出基址随之变化。
// 被选 lane l 的值为 128 + l，未选为 l，64 个值互不相同，可以检查顺序。
std::vector<std::uint8_t> selection_input(unsigned m) {
  constexpr unsigned mix[4] = {0x0000, 0xFFFF, 0x6996, 0x3C5A};
  std::vector<std::uint8_t> in(64);
  for (unsigned l = 0; l < 64; ++l) {
    const bool keep = (((m ^ mix[l / 16]) >> (l % 16)) & 1) != 0;
    in[l] = static_cast<std::uint8_t>(keep ? 128 + l : l);
  }
  return in;
}

// 交替出现的选择段与非选择段，段长 1..max_run，阈值 128。
std::vector<std::uint8_t> runs_input(std::size_t n, unsigned max_run, std::uint32_t seed) {
  std::mt19937 rng(seed);
  std::vector<std::uint8_t> in(n);
  bool keep = false;
  for (std::size_t i = 0; i < n;) {
    const std::size_t len = 1 + rng() % max_run;
    for (std::size_t e = std::min(n, i + len); i < e; ++i) {
      in[i] = static_cast<std::uint8_t>(keep ? 128 + rng() % 128 : rng() % 128);
    }
    keep = !keep;
  }
  return in;
}

const std::uint8_t thresholds[] = {0, 1, 128, 255};
constexpr std::uint8_t sentinel = 0xA5;
} // namespace

// A..H 的例子：选择位 1 0 1 1 0 0 1 0 即 m = 0b01001101 = 0x4D。
static_assert(compress_table[0x4D] == CompressRow{0, 2, 3, 6, 0xFF, 0xFF, 0xFF, 0xFF});
// 5.5 节表中的其余四行。
constexpr std::uint8_t X = 0xFF;
static_assert(compress_table[0x00] == CompressRow{X, X, X, X, X, X, X, X});
static_assert(compress_table[0x01] == CompressRow{0, X, X, X, X, X, X, X});
static_assert(compress_table[0x80] == CompressRow{7, X, X, X, X, X, X, X});
static_assert(compress_table[0xFF] == CompressRow{0, 1, 2, 3, 4, 5, 6, 7});

// 在 x86 上也能验证 NEON 的表：用标量模拟 vtbl1_u8（索引 >= 8 输出 0）。
TEST(Ch05, CompressTableModel) {
  const std::uint8_t data[8] = {10, 11, 12, 13, 14, 15, 16, 17};
  for (unsigned m = 0; m < 256; ++m) {
    std::uint8_t packed[8];
    for (unsigned q = 0; q < 8; ++q) {
      const std::uint8_t idx = compress_table[m][q];
      packed[q] = idx < 8 ? data[idx] : 0;
    }
    const auto k = static_cast<unsigned>(std::popcount(m));
    std::vector<std::uint8_t> expected;
    for (unsigned b = 0; b < 8; ++b) {
      if ((m >> b) & 1) {
        expected.push_back(data[b]);
      }
    }
    expected.resize(8, 0); // 前 k 项是被选元素，其余为 0
    EXPECT_TRUE(std::equal(expected.begin(), expected.end(), packed)) << "m=" << m << " k=" << k;
  }
}

TEST(Ch05, AllSelections16) {
  for (const auto &impl : filter_bytes_impls()) {
    for (unsigned m = 0; m < 65536; ++m) {
      const auto in = selection_input(m);
      const auto expected = reference_filter(in, 128);
      std::vector<std::uint8_t> out(64 + 16, sentinel);
      const std::size_t k = impl.fn(in, out, 128);
      ASSERT_EQ(k, expected.size()) << impl.name << " m=" << m;
      ASSERT_TRUE(std::equal(expected.begin(), expected.end(), out.begin()))
          << impl.name << " m=" << m;
      // out[in.size()..) 不得被写。
      ASSERT_TRUE(std::all_of(out.begin() + 64, out.end(), [](auto b) { return b == sentinel; }))
          << impl.name << " m=" << m;
      auto inplace = in;
      ASSERT_EQ(impl.fn(inplace, inplace, 128), k) << impl.name << " m=" << m;
      ASSERT_TRUE(std::equal(expected.begin(), expected.end(), inplace.begin()))
          << impl.name << " m=" << m;
    }
  }
}

TEST(Ch05, LengthsThresholdsInPlace) {
  std::vector<std::size_t> lengths;
  for (std::size_t n = 0; n <= 129; ++n) {
    lengths.push_back(n);
  }
  lengths.push_back(1000);
  lengths.push_back(4099);
  for (const auto &impl : filter_bytes_impls()) {
    for (const auto n : lengths) {
      const auto in = test::random_bytes(n, static_cast<std::uint32_t>(n));
      for (const auto t : thresholds) {
        const auto expected = reference_filter(in, t);
        std::vector<std::uint8_t> out(n + 32, sentinel);
        ASSERT_EQ(impl.fn(in, out, t), expected.size()) << impl.name << " n=" << n << " t=" << +t;
        EXPECT_TRUE(std::equal(expected.begin(), expected.end(), out.begin()))
            << impl.name << " n=" << n << " t=" << +t;
        EXPECT_TRUE(std::all_of(out.begin() + static_cast<std::ptrdiff_t>(n), out.end(),
                                [](auto b) { return b == sentinel; }))
            << impl.name << " n=" << n << " t=" << +t;
        auto inplace = in;
        ASSERT_EQ(impl.fn(inplace, inplace, t), expected.size()) << impl.name << " n=" << n;
        EXPECT_TRUE(std::equal(expected.begin(), expected.end(), inplace.begin()))
            << impl.name << " n=" << n << " t=" << +t;
      }
    }
  }
}

// 连续成段选择：大量块的选择位全 0 或全 1，块内也有段边界。
TEST(Ch05, RunsOfSelection) {
  for (const auto &impl : filter_bytes_impls()) {
    for (const unsigned max_run : {3u, 40u, 300u}) {
      const auto in = runs_input(20000, max_run, max_run);
      const auto expected = reference_filter(in, 128);
      std::vector<std::uint8_t> out(in.size());
      ASSERT_EQ(impl.fn(in, out, 128), expected.size()) << impl.name << " run=" << max_run;
      EXPECT_TRUE(std::equal(expected.begin(), expected.end(), out.begin()))
          << impl.name << " run=" << max_run;
    }
  }
}

#if defined(__unix__) || defined(__APPLE__)
// in 与 out 都贴着保护页，out 恰好 n 个字节：任何越过 in.size() 的读或写都会触发 SIGSEGV。
// 阈值 0 保留全部字节，此时 j == i，最后一个完整块的 store 恰好写到 out 末尾。
TEST(Ch05, GuardPage) {
  test::GuardedBuffer gin, gout;
  std::vector<std::size_t> lengths;
  for (std::size_t n = 0; n <= 129; ++n) {
    lengths.push_back(n);
  }
  lengths.push_back(1000);
  for (const auto &impl : filter_bytes_impls()) {
    for (const auto n : lengths) {
      const auto data = test::random_bytes(n, static_cast<std::uint32_t>(n + 7));
      for (const auto t : {std::uint8_t{0}, std::uint8_t{128}}) {
        const auto expected = reference_filter(data, t);
        std::copy(data.begin(), data.end(), gin.tail(n));
        const MutableBytes out(gout.tail(n), n);
        ASSERT_EQ(impl.fn(Bytes(gin.tail(n), n), out, t), expected.size()) << impl.name;
        EXPECT_TRUE(std::equal(expected.begin(), expected.end(), out.begin()))
            << impl.name << " n=" << n;
        std::copy(data.begin(), data.end(), gout.tail(n));
        ASSERT_EQ(impl.fn(out, out, t), expected.size()) << impl.name << " in-place n=" << n;
        EXPECT_TRUE(std::equal(expected.begin(), expected.end(), out.begin()))
            << impl.name << " in-place n=" << n;
      }
    }
  }
}

TEST(Ch05Exercise, FilterExact) {
  test::exercise([] {
    test::GuardedBuffer gout;
    for (const auto &impl : filter_bytes_exact_impls()) {
      // 全部 65536 种 16 元素选择，输出贴保护页且容量恰好为 k。
      for (unsigned m = 0; m < 65536; ++m) {
        const auto in = selection_input(m);
        const auto expected = reference_filter(in, 128);
        const std::size_t k = expected.size();
        const MutableBytes out(gout.tail(k), k);
        ASSERT_EQ(impl.fn(in, out, 128), k) << impl.name << " m=" << m;
        ASSERT_TRUE(std::equal(expected.begin(), expected.end(), out.begin()))
            << impl.name << " m=" << m;
      }
      for (std::size_t n = 0; n <= 300; ++n) {
        const auto in = test::random_bytes(n, static_cast<std::uint32_t>(n + 11));
        for (const auto t : thresholds) {
          const auto expected = reference_filter(in, t);
          const std::size_t k = expected.size();
          // 容量大于 k 时，out[k..) 必须保持原样。
          std::vector<std::uint8_t> big(n + 16, sentinel);
          ASSERT_EQ(impl.fn(in, big, t), k) << impl.name << " n=" << n;
          EXPECT_TRUE(std::equal(expected.begin(), expected.end(), big.begin())) << impl.name;
          EXPECT_TRUE(std::all_of(big.begin() + static_cast<std::ptrdiff_t>(k), big.end(),
                                  [](auto b) { return b == sentinel; }))
              << impl.name << " n=" << n << " t=" << +t;
          // 原地：out[k..n) 仍是原输入。
          auto inplace = in;
          ASSERT_EQ(impl.fn(inplace, inplace, t), k) << impl.name << " n=" << n;
          EXPECT_TRUE(std::equal(expected.begin(), expected.end(), inplace.begin())) << impl.name;
          EXPECT_TRUE(std::equal(inplace.begin() + static_cast<std::ptrdiff_t>(k), inplace.end(),
                                 in.begin() + static_cast<std::ptrdiff_t>(k)))
              << impl.name << " in-place n=" << n << " t=" << +t;
        }
      }
    }
  });
}

TEST(Ch05Exercise, ExpandBytes) {
  test::exercise([] {
    test::GuardedBuffer gin, gout;
    for (const auto &impl : expand_bytes_impls()) {
      // A..H 的逆过程：A C D G 按选择位 1 0 1 1 0 0 1 0 放回。
      const std::array<std::uint8_t, 4> packed = {'A', 'C', 'D', 'G'};
      const std::array<std::uint64_t, 1> bitmap1 = {0x4D};
      std::array<std::uint8_t, 8> out8{};
      ASSERT_EQ(impl.fn(packed, bitmap1, out8), 4u) << impl.name;
      const std::array<std::uint8_t, 8> want8 = {'A', 0, 'C', 'D', 0, 0, 'G', 0};
      EXPECT_EQ(out8, want8) << impl.name;
      // 随机位图；in 恰好 k 个字节、out 恰好 n 个字节，都贴保护页。
      std::mt19937_64 rng(5);
      for (std::size_t n = 0; n <= 300; ++n) {
        std::vector<std::uint64_t> bitmap((n + 63) / 64 + 1);
        for (auto &w : bitmap) {
          w = rng() & rng(); // 约 25% 置位；多出的一个字和 n 之后的位应被忽略
        }
        std::vector<std::uint8_t> want(n);
        std::size_t k = 0;
        const auto src = test::random_bytes(n, static_cast<std::uint32_t>(n));
        for (std::size_t i = 0; i < n; ++i) {
          if ((bitmap[i / 64] >> (i % 64)) & 1) {
            want[i] = src[k++];
          }
        }
        std::copy(src.begin(), src.begin() + static_cast<std::ptrdiff_t>(k), gin.tail(k));
        const MutableBytes out(gout.tail(n), n);
        ASSERT_EQ(impl.fn(Bytes(gin.tail(k), k), bitmap, out), k) << impl.name << " n=" << n;
        EXPECT_TRUE(std::equal(want.begin(), want.end(), out.begin())) << impl.name << " n=" << n;
      }
    }
  });
}
#endif
