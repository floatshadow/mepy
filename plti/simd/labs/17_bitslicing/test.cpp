#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <array>
#include <random>

using namespace simd;
using namespace simd::ch17;

namespace {
using Block = std::array<std::uint8_t, 64>;

Block filled(std::uint8_t x) {
  Block b;
  b.fill(x);
  return b;
}

// 代表性的 64 字节块：全 0、全 0xFF、0..255 依次排成 4 块（每个值都出现一次）、随机块。
std::vector<Block> sample_blocks() {
  std::vector<Block> v{filled(0x00), filled(0xFF)};
  for (unsigned q = 0; q < 4; ++q) {
    Block b;
    for (unsigned i = 0; i < 64; ++i) {
      b[i] = static_cast<std::uint8_t>(64 * q + i);
    }
    v.push_back(b);
  }
  for (std::uint32_t seed = 0; seed < 100; ++seed) {
    const auto r = test::random_bytes(64, seed);
    Block b;
    std::copy(r.begin(), r.end(), b.begin());
    v.push_back(b);
  }
  return v;
}

bool is_digit(std::uint8_t x) { return x >= '0' && x <= '9'; }
bool is_upper(std::uint8_t x) { return x >= 'A' && x <= 'Z'; }
bool is_lower(std::uint8_t x) { return x >= 'a' && x <= 'z'; }

template <class Pred> std::uint64_t byte_bitmap(const Block &b, Pred pred) {
  std::uint64_t m = 0;
  for (unsigned i = 0; i < 64; ++i) {
    m |= std::uint64_t{pred(b[i])} << i;
  }
  return m;
}
} // namespace

// 17.1 节的手算例子："01234567" 的 8 个平面。
TEST(Ch17, TransposeDigitsExample) {
  const Byte8 in = {'0', '1', '2', '3', '4', '5', '6', '7'};
  const Byte8 expected = {0xAA, 0xCC, 0xF0, 0x00, 0xFF, 0xFF, 0x00, 0x00};
  for (const auto &impl : transpose8x8_impls()) {
    EXPECT_EQ(impl.fn(in), expected) << impl.name;
  }
}

// 每个输入只置一个 bit：in[i] = 1 << k 必须落在 out[k] 的 bit i，其余平面为 0。
// 位置或平面编号的任何镜像都会在这 64 种情况中的某一种上暴露。
TEST(Ch17, TransposeSingleBit) {
  for (const auto &impl : transpose8x8_impls()) {
    for (unsigned i = 0; i < 8; ++i) {
      for (unsigned k = 0; k < 8; ++k) {
        Byte8 in{};
        in[i] = static_cast<std::uint8_t>(1u << k);
        Byte8 expected{};
        expected[k] = static_cast<std::uint8_t>(1u << i);
        EXPECT_EQ(impl.fn(in), expected) << impl.name << " i=" << i << " k=" << k;
      }
    }
  }
}

TEST(Ch17, TransposeRandomRoundTrip) {
  std::mt19937_64 rng(0x17);
  for (int t = 0; t < 10000; ++t) {
    const auto in = std::bit_cast<Byte8>(rng());
    const Byte8 expected = transpose8x8_scalar(in);
    for (const auto &impl : transpose8x8_impls()) {
      const Byte8 out = impl.fn(in);
      EXPECT_EQ(out, expected) << impl.name;
      EXPECT_EQ(impl.fn(out), in) << impl.name; // 转置两次回到原矩阵
    }
  }
}

// 64 个位置 x 8 个 bit：p[i] = 1 << k 必须只让平面 k 的 bit i 为 1。
TEST(Ch17, Bitplanes64SingleBit) {
  for (const auto &impl : bitplanes64_impls()) {
    for (unsigned i = 0; i < 64; ++i) {
      for (unsigned k = 0; k < 8; ++k) {
        Block b{};
        b[i] = static_cast<std::uint8_t>(1u << k);
        Planes expected{};
        expected[k] = std::uint64_t{1} << i;
        EXPECT_EQ(impl.fn(b.data()), expected) << impl.name << " i=" << i << " k=" << k;
      }
    }
  }
}

TEST(Ch17, Bitplanes64MatchesScalarAndRoundTrips) {
  std::vector<Block> blocks = sample_blocks();
  for (unsigned c = 0; c < 256; ++c) {
    blocks.push_back(filled(static_cast<std::uint8_t>(c))); // 单个字节值填满整块
  }
  for (const Block &b : blocks) {
    const Planes expected = bitplanes64_scalar(b.data());
    for (const auto &impl : bitplanes64_impls()) {
      EXPECT_EQ(impl.fn(b.data()), expected) << impl.name;
    }
    Block back{};
    from_bitplanes64_scalar(expected, back.data());
    EXPECT_EQ(back, b);
  }
  // 整块同一个字节 c 时，平面 k 是全 1 或全 0，取决于 c 的 bit k。
  const Planes p = bitplanes64_scalar(filled(0x35).data());
  EXPECT_EQ(p, (Planes{~0ull, 0, ~0ull, 0, ~0ull, ~0ull, 0, 0}));
}

// 对全部 256 个常量 c，eq_const_planes 与逐字节比较一致。
TEST(Ch17, EqConstAllValues) {
  for (const Block &b : sample_blocks()) {
    const Planes planes = bitplanes64_scalar(b.data());
    for (unsigned c = 0; c < 256; ++c) {
      const auto byte_c = static_cast<std::uint8_t>(c);
      EXPECT_EQ(eq_const_planes(planes, byte_c),
                byte_bitmap(b, [byte_c](std::uint8_t x) { return x == byte_c; }))
          << "c=" << c;
    }
  }
}

// 17.5 节的手算例子：在 "01234567" 的平面上，eq_const('5') 只命中位置 5，前 8 个位置都是数字。
TEST(Ch17, EqConstDigitsExample) {
  const Bytes text = bytes("01234567");
  const Planes p = load_planes(text.data(), text.size(), bitplanes64_scalar);
  EXPECT_EQ(p, (Planes{0xAA, 0xCC, 0xF0, 0x00, 0xFF, 0xFF, 0x00, 0x00}));
  EXPECT_EQ(p[0] & ~p[1], 0x22u); // 前两个因子 B0 与 ~B1
  EXPECT_EQ(eq_const_planes(p, '5'), 0x20u);
  EXPECT_EQ(is_digit_planes(p), 0xFFu);
}

TEST(Ch17, AsciiClasses) {
  for (const Block &b : sample_blocks()) {
    const Planes planes = bitplanes64_scalar(b.data());
    const Classes cls = ascii_classes_planes(planes);
    EXPECT_EQ(is_digit_planes(planes), byte_bitmap(b, is_digit));
    EXPECT_EQ(cls.digit, byte_bitmap(b, is_digit));
    EXPECT_EQ(cls.upper, byte_bitmap(b, is_upper));
    EXPECT_EQ(cls.lower, byte_bitmap(b, is_lower));
  }
}

// 17.6 节：填零的尾部块。c = 0x00 的公式是 8 个 ~B[k] 的 AND，填充位置全部通过。
TEST(Ch17, TailNeedsValidMask) {
  const Bytes text = bytes("ab0");
  const Planes planes = load_planes(text.data(), text.size(), bitplanes64_scalar);
  const std::uint64_t valid = valid_mask(text.size());
  EXPECT_EQ(valid, 0b111u);
  // 忘记 valid mask：位置 3..63 共 61 个假阳性。
  const std::uint64_t raw = eq_const_planes(planes, 0x00);
  EXPECT_EQ(raw, ~valid);
  EXPECT_EQ(std::popcount(raw), 61);
  EXPECT_EQ(raw & valid, 0u);
  // 补集类别同样受影响："不是数字"在填充位置为 1。
  EXPECT_EQ(~is_digit_planes(planes), ~std::uint64_t{0b100});
  EXPECT_EQ(~is_digit_planes(planes) & valid, 0b011u);
  // c 至少有一位为 1 时公式含某个 B[k]，它在填充处为 0。eq_const 只在 c = 0x00 时受填充影响。
  EXPECT_EQ(eq_const_planes(planes, 'a'), 0b001u);
}

TEST(Ch17, EqConstBitmapLengths) {
  const std::size_t lengths[] = {0, 1, 2, 63, 64, 65, 127, 128, 129, 1000};
  for (const auto &impl : bitplanes64_impls()) {
    for (const std::size_t n : lengths) {
      auto in = test::random_bytes(n, static_cast<std::uint32_t>(n));
      for (std::size_t i = 0; i < n; i += 3) {
        in[i] = 0x00; // 让 c = 0x00 在有效位置也有命中
      }
      for (const unsigned c : {0x00u, 0x61u, 0xFFu}) {
        std::vector<std::uint64_t> out((n + 63) / 64 + 1, 0xDEAD);
        eq_const_bitmap(in, static_cast<std::uint8_t>(c), out, impl.fn);
        std::vector<std::uint64_t> expected((n + 63) / 64 + 1, 0);
        for (std::size_t j = 0; j < n; ++j) {
          expected[j / 64] |= std::uint64_t{in[j] == c} << (j % 64);
        }
        expected.back() = 0xDEAD; // 契约之外的字不被写
        EXPECT_EQ(out, expected) << impl.name << " n=" << n << " c=" << c;
      }
    }
  }
}

// 输入贴着保护页：整块只在剩余 >= 64 字节时直接读，尾部先复制，不越界。
TEST(Ch17, EqConstBitmapGuardPage) {
  test::GuardedBuffer buf;
  for (const auto &impl : bitplanes64_impls()) {
    for (const std::size_t n : {1, 7, 63, 64, 65, 130}) {
      std::uint8_t *p = buf.tail(n);
      std::fill_n(p, n, std::uint8_t{'x'});
      std::vector<std::uint64_t> out((n + 63) / 64);
      eq_const_bitmap({p, n}, 'x', out, impl.fn);
      for (std::size_t w = 0; w < out.size(); ++w) {
        EXPECT_EQ(out[w], valid_mask(n - 64 * w)) << impl.name << " n=" << n;
      }
    }
  }
}

TEST(Ch17Exercise, TransposeInverse) {
  test::exercise([] {
    std::mt19937_64 rng(0x71);
    for (int t = 0; t < 10000; ++t) {
      const auto in = std::bit_cast<Byte8>(rng());
      EXPECT_EQ(transpose8x8_inverse_swar(transpose8x8_swar(in)), in);
      EXPECT_EQ(transpose8x8_swar(transpose8x8_inverse_swar(in)), in);
    }
    for (const auto &impl : from_bitplanes64_impls()) {
      for (const Block &b : sample_blocks()) {
        Block back{};
        impl.fn(bitplanes64_scalar(b.data()), back.data());
        EXPECT_EQ(back, b) << impl.name;
      }
      for (unsigned i = 0; i < 64; ++i) {
        for (unsigned k = 0; k < 8; ++k) {
          Planes planes{};
          planes[k] = std::uint64_t{1} << i;
          Block expected{};
          expected[i] = static_cast<std::uint8_t>(1u << k);
          Block back{};
          impl.fn(planes, back.data());
          EXPECT_EQ(back, expected) << impl.name << " i=" << i << " k=" << k;
        }
      }
    }
  });
}

// 把输入随机切成 chunk 逐段调用，拼起来与逐字节参考一致。
TEST(Ch17Exercise, PairMatchChunks) {
  test::exercise([] {
    // 小字母表让匹配密集。包含 0x00，填充字节与它相同，忘记 valid mask 会出错。
    static constexpr std::uint8_t alphabet[] = {'a', 'b', 'x', 0x00};
    const std::pair<std::uint8_t, std::uint8_t> patterns[] = {
        {'a', 'b'}, {'a', 'a'}, {0x00, 'b'}, {'b', 0x00}, {0x00, 0x00}};
    std::mt19937 rng(0x5a17);
    for (int t = 0; t < 300; ++t) {
      const std::size_t n = rng() % 400;
      std::vector<std::uint8_t> in(n);
      for (auto &x : in) {
        x = alphabet[rng() % 4];
      }
      for (const auto &[first, second] : patterns) {
        std::vector<bool> expected(n);
        for (std::size_t j = 1; j < n; ++j) {
          expected[j] = in[j - 1] == first && in[j] == second;
        }
        std::vector<bool> got(n);
        bool carry = false;
        std::size_t start = 0;
        do {
          // chunk 长度 0..150：覆盖空 chunk、不足一块、恰好整块与跨多块。
          const std::size_t len = std::min<std::size_t>(rng() % 151, n - start);
          std::vector<std::uint64_t> out((len + 63) / 64 + 1, 0xDEAD);
          carry = pair_match_chunk({in.data() + start, len}, first, second, out, carry);
          for (std::size_t j = 0; j < len; ++j) {
            got[start + j] = (out[j / 64] >> (j % 64)) & 1;
          }
          if (len % 64 != 0) {
            EXPECT_EQ(out[len / 64] >> (len % 64), 0u) << "chunk 之外的位必须为 0";
          }
          EXPECT_EQ(out.back(), 0xDEADu);
          start += len;
        } while (start < n);
        EXPECT_EQ(got, expected) << "n=" << n << " first=" << int(first)
                                 << " second=" << int(second);
      }
    }
  });
}
