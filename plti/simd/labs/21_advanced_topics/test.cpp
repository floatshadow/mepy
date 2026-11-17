#include "kernels.hpp"
#include "simd/testing.hpp"
#include <string>

using namespace simd;
using namespace simd::ch21;

namespace {
enum class Dist { uniform, skew90, same, distinct, small };
const Dist dists[] = {Dist::uniform, Dist::skew90, Dist::same, Dist::distinct, Dist::small};

// 四种 bench 中的分布，另加三个值的小字母表：一块 16 个字节里出现多组重复。
std::vector<std::uint8_t> make_input(Dist d, std::size_t n, std::uint32_t seed = 0x51ad) {
  std::mt19937 rng(seed);
  std::vector<std::uint8_t> v(n);
  for (std::size_t i = 0; i < n; ++i) {
    switch (d) {
    case Dist::uniform:
      v[i] = static_cast<std::uint8_t>(rng());
      break;
    case Dist::skew90:
      v[i] = rng() % 10 != 0 ? 0x20 : static_cast<std::uint8_t>(rng());
      break;
    case Dist::same:
      v[i] = 0xFF;
      break;
    case Dist::distinct:
      v[i] = static_cast<std::uint8_t>(i * 7); // 7 与 256 互素，连续 256 个互不相同
      break;
    case Dist::small:
      v[i] = static_cast<std::uint8_t>(rng() % 3);
      break;
    }
  }
  return v;
}

// 由 32 个随机词组成的文本，词之间用空格分隔，重复很多，适合 LZ。
std::vector<std::uint8_t> word_text(std::size_t n, std::uint32_t seed = 0x51ad) {
  std::mt19937 rng(seed);
  std::vector<std::string> words(32);
  for (auto &w : words) {
    for (std::size_t k = 0, len = 2 + rng() % 7; k < len; ++k) {
      w.push_back(static_cast<char>('a' + rng() % 26));
    }
  }
  std::vector<std::uint8_t> v;
  while (v.size() < n) {
    for (const char c : words[rng() % words.size()]) {
      v.push_back(static_cast<std::uint8_t>(c));
    }
    v.push_back(' ');
  }
  v.resize(n);
  return v;
}
} // namespace

// 21.4 节的折叠例子：GF(2) 上 (A * x^3 ^ B) mod P == ((A * (x^3 mod P)) ^ B) mod P。
namespace {
constexpr unsigned clmul(unsigned a, unsigned b) { // 无进位乘法
  unsigned r = 0;
  for (unsigned i = 0; i < 16; ++i) {
    if ((b >> i) & 1) {
      r ^= a << i;
    }
  }
  return r;
}
constexpr unsigned polymod(unsigned m, unsigned p, unsigned deg) { // m mod p，p 的次数为 deg
  for (unsigned i = 16; i-- > deg;) {
    if ((m >> i) & 1) {
      m ^= p << (i - deg);
    }
  }
  return m;
}
constexpr unsigned crc_toy_p = 0b1011; // x^3 + x + 1
static_assert(polymod(0b11100, crc_toy_p, 3) == 1);
static_assert(polymod(1u << 3, crc_toy_p, 3) == 0b011);
static_assert(clmul(0b11, 0b011) == 0b101);
static_assert(polymod(clmul(0b11, polymod(1u << 3, crc_toy_p, 3)) ^ 0b100, crc_toy_p, 3) == 1);
} // namespace

// 21.1 节的 conflict 例子放进一个完整的 16 字节块，使 avx512cd 走向量路径而非标量尾部。
TEST(Ch21, HistogramConflictBlock) {
  std::vector<std::uint8_t> in = {7, 7, 7, 255};
  for (std::uint8_t x = 10; x < 22; ++x) {
    in.push_back(x);
  }
  ASSERT_EQ(in.size(), 16u);
  for (const auto &impl : histogram_impls()) {
    const Histogram h = impl.fn(in);
    EXPECT_EQ(h[7], 3u) << impl.name;
    EXPECT_EQ(h[255], 1u) << impl.name;
    for (std::size_t x = 10; x < 22; ++x) {
      EXPECT_EQ(h[x], 1u) << impl.name << " x=" << x;
    }
    EXPECT_EQ(h[0], 0u) << impl.name;
  }
}

TEST(Ch21, HistogramSmallExample) {
  const std::vector<std::uint8_t> in = {7, 7, 7, 255};
  for (const auto &impl : histogram_impls()) {
    const Histogram h = impl.fn(in);
    EXPECT_EQ(h[7], 3u) << impl.name;
    EXPECT_EQ(h[255], 1u) << impl.name;
    EXPECT_EQ(h[0], 0u) << impl.name;
  }
}

// 长度 0..200 覆盖 4 字节与 16 字节分组的全部余数，1e5 跨过 64 KiB 的倒出边界。
TEST(Ch21, HistogramDistributions) {
  for (const Dist d : dists) {
    for (std::size_t n = 0; n <= 200; ++n) {
      const auto in = make_input(d, n, static_cast<std::uint32_t>(n));
      const Histogram expected = histogram_scalar(in);
      for (const auto &impl : histogram_impls()) {
        EXPECT_EQ(impl.fn(in), expected) << impl.name << " n=" << n;
      }
    }
    const auto in = make_input(d, 100000);
    const Histogram expected = histogram_scalar(in);
    std::uint64_t total = 0;
    for (const auto c : expected) {
      total += c;
    }
    EXPECT_EQ(total, 100000u);
    for (const auto &impl : histogram_impls()) {
      EXPECT_EQ(impl.fn(in), expected) << impl.name;
    }
  }
}

TEST(Ch21, HistogramGuardPage) {
  test::GuardedBuffer buf;
  for (std::size_t n = 0; n <= 70; ++n) {
    const auto data = make_input(Dist::small, n);
    std::uint8_t *p = buf.tail(n);
    std::copy(data.begin(), data.end(), p);
    const Histogram expected = histogram_scalar(data);
    for (const auto &impl : histogram_impls()) {
      EXPECT_EQ(impl.fn(Bytes(p, n)), expected) << impl.name << " n=" << n;
    }
  }
}

TEST(Ch21, CommonPrefixEqualAndFirstByte) {
  for (std::size_t n = 0; n <= 200; ++n) {
    const auto a = test::random_bytes(n);
    auto b = a;
    for (const auto &impl : common_prefix_impls()) {
      EXPECT_EQ(impl.fn(a, b), n) << impl.name << " n=" << n;
    }
    if (n > 0) {
      b[0] ^= 1;
      for (const auto &impl : common_prefix_impls()) {
        EXPECT_EQ(impl.fn(a, b), 0u) << impl.name << " n=" << n;
      }
    }
  }
}

// 不同点放在 16 与 64 字节块边界前后。
TEST(Ch21, CommonPrefixMismatchPositions) {
  const std::size_t positions[] = {1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 199};
  const auto a = test::random_bytes(200);
  for (const std::size_t p : positions) {
    auto b = a;
    b[p] ^= 0x80;
    b[199] ^= 1; // p 之后的差异不影响结果
    for (const auto &impl : common_prefix_impls()) {
      EXPECT_EQ(impl.fn(a, b), p) << impl.name << " p=" << p;
      EXPECT_EQ(impl.fn(b, a), p) << impl.name << " p=" << p;
    }
  }
}

// a 是 b 的前缀：结果是较短的长度，较长一方超出部分的内容无关。
TEST(Ch21, CommonPrefixUnequalLengths) {
  const auto b = test::random_bytes(300);
  for (const std::size_t n : {0, 1, 15, 16, 17, 63, 64, 65, 129, 299}) {
    const Bytes a = Bytes(b).first(n);
    for (const auto &impl : common_prefix_impls()) {
      EXPECT_EQ(impl.fn(a, b), n) << impl.name << " n=" << n;
      EXPECT_EQ(impl.fn(b, a), n) << impl.name << " n=" << n;
    }
  }
}

// a 与 b 各自贴着一个保护页：整块 load 越过 min(a.size(), b.size()) 就会段错误。
TEST(Ch21, CommonPrefixGuardPage) {
  test::GuardedBuffer ga, gb;
  for (std::size_t n = 0; n <= 130; ++n) {
    const auto data = test::random_bytes(n);
    std::uint8_t *pa = ga.tail(n);
    std::uint8_t *pb = gb.tail(n);
    std::copy(data.begin(), data.end(), pa);
    std::copy(data.begin(), data.end(), pb);
    for (const auto &impl : common_prefix_impls()) {
      EXPECT_EQ(impl.fn(Bytes(pa, n), Bytes(pb, n)), n) << impl.name << " n=" << n;
      if (n > 0) {
        pb[n - 1] ^= 1;
        EXPECT_EQ(impl.fn(Bytes(pa, n), Bytes(pb, n)), n - 1) << impl.name << " n=" << n;
        pb[n - 1] ^= 1;
      }
    }
  }
}

// "abcd" 出现三次：前 4 个是 literal，位置 4 与位置 0 的候选重叠匹配 8 个字节。
TEST(Ch21, LzGreedyExample) {
  const Bytes in = bytes("abcdabcdabcd");
  for (const auto &impl : common_prefix_impls()) {
    const LzStats s = lz_greedy(in, impl.fn, 16);
    EXPECT_EQ(s.literals, 4u) << impl.name;
    EXPECT_EQ(s.matches, 1u) << impl.name;
    EXPECT_EQ(s.matched_bytes, 8u) << impl.name;
    EXPECT_EQ(s.candidates, 1u) << impl.name;
    EXPECT_EQ(s.encoded_bytes(), 8u) << impl.name;
  }
  EXPECT_EQ(lz_greedy(in, common_prefix_scalar, 0).literals, 12u);
}

// prefix 的实现不影响解析结果。
TEST(Ch21, LzGreedySameStatsForAllPrefixImpls) {
  const auto text = word_text(1 << 15);
  for (const unsigned depth : {1u, 8u, 64u}) {
    const LzStats expected = lz_greedy(text, common_prefix_scalar, depth);
    EXPECT_EQ(expected.literals + expected.matched_bytes, text.size());
    EXPECT_LT(expected.encoded_bytes(), text.size());
    for (const auto &impl : common_prefix_impls()) {
      const LzStats s = lz_greedy(text, impl.fn, depth);
      EXPECT_EQ(s.candidates, expected.candidates) << impl.name << " depth=" << depth;
      EXPECT_EQ(s.matches, expected.matches) << impl.name << " depth=" << depth;
      EXPECT_EQ(s.matched_bytes, expected.matched_bytes) << impl.name << " depth=" << depth;
    }
  }
}

TEST(Ch21Exercise, HistogramNibbles) {
  test::exercise([] {
    for (const Dist d : dists) {
      for (const std::size_t n : {0, 1, 15, 16, 17, 63, 64, 65, 200, 100000}) {
        const auto in = make_input(d, n);
        const Histogram h = histogram_scalar(in);
        NibbleHistogram expected{};
        for (std::size_t x = 0; x < 256; ++x) {
          expected[x >> 4] += h[x];
        }
        // 1e5 个 0xFF 使同一个 8 位累加器在一轮中被加满，检查倒出的轮数。
        for (const auto &impl : histogram_nibbles_impls()) {
          EXPECT_EQ(impl.fn(in), expected) << impl.name << " n=" << n;
        }
      }
    }
  });
}
