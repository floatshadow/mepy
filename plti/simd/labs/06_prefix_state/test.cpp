#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <cstring>
#include <string>

using namespace simd;
using namespace simd::ch06;

namespace {
std::vector<std::uint32_t> random_u32(std::size_t n, std::uint32_t seed) {
  std::mt19937 rng(seed);
  std::vector<std::uint32_t> v(n);
  for (auto &x : v) {
    x = static_cast<std::uint32_t>(rng()); // 取满 32 位，和会多次回绕
  }
  return v;
}

// 随机的 '('、')' 与其他字节，三者比例约为 2:2:1。
std::vector<std::uint8_t> random_brackets(std::size_t n, std::mt19937 &rng) {
  std::vector<std::uint8_t> v(n);
  for (auto &c : v) {
    const unsigned r = rng() % 5;
    c = r < 2 ? '(' : r < 4 ? ')' : 'x';
  }
  return v;
}

// 单调不减的随机切点，元素属于 0..n，可能重复，因而可能产生空块。
std::vector<std::size_t> random_cuts(std::size_t n, std::mt19937 &rng) {
  std::vector<std::size_t> cuts(rng() % 9);
  for (auto &c : cuts) {
    c = rng() % (n + 1);
  }
  std::sort(cuts.begin(), cuts.end());
  return cuts;
}
} // namespace

TEST(Ch06, ScanExample) {
  const std::vector<std::uint32_t> in = {3, 1, 4, 2};
  for (const auto &impl : delta_decode_impls()) {
    std::vector<std::uint32_t> out(4);
    EXPECT_EQ(impl.fn(in, out, 0), 10u) << impl.name;
    EXPECT_EQ(out, (std::vector<std::uint32_t>{3, 4, 8, 10})) << impl.name;
    EXPECT_EQ(impl.fn(in, out, 100), 110u) << impl.name;
    EXPECT_EQ(out, (std::vector<std::uint32_t>{103, 104, 108, 110})) << impl.name;
  }
}

// lane k 为 1、其余为 0 的输入：输出从位置 k 起为 1。若移位方向或 alignr 的操作数顺序写反，
// 1 会出现在 k 之前或者丢失。
TEST(Ch06, DeltaDecodeOneHot) {
  for (const auto &impl : delta_decode_impls()) {
    for (std::size_t k = 0; k < 32; ++k) {
      std::vector<std::uint32_t> in(32, 0), out(32);
      in[k] = 1;
      EXPECT_EQ(impl.fn(in, out, 0), 1u) << impl.name;
      for (std::size_t j = 0; j < 32; ++j) {
        EXPECT_EQ(out[j], j >= k ? 1u : 0u) << impl.name << " k=" << k << " j=" << j;
      }
    }
  }
}

TEST(Ch06, DeltaDecodeLengthsAndCarry) {
  std::vector<std::size_t> lengths;
  for (std::size_t n = 0; n <= 70; ++n) {
    lengths.push_back(n);
  }
  lengths.insert(lengths.end(), {1000, 4099});
  for (const auto &impl : delta_decode_impls()) {
    for (const auto n : lengths) {
      const auto in = random_u32(n, static_cast<std::uint32_t>(n));
      const std::uint32_t carry = 0xFFFFFFF0u + static_cast<std::uint32_t>(n);
      std::vector<std::uint32_t> expected(n), out(n), inplace = in;
      const auto expected_last = delta_decode_scalar(in, expected, carry);
      EXPECT_EQ(impl.fn(in, out, carry), expected_last) << impl.name << " n=" << n;
      EXPECT_EQ(out, expected) << impl.name << " n=" << n;
      impl.fn(inplace, inplace, carry);
      EXPECT_EQ(inplace, expected) << impl.name << " n=" << n;
    }
  }
}

// 分段调用并传递返回值，拼接结果等于一次处理整个输入。
TEST(Ch06, DeltaDecodeChunked) {
  std::mt19937 rng(7);
  const auto in = random_u32(300, 1);
  std::vector<std::uint32_t> expected(in.size());
  delta_decode_scalar(in, expected, 5);
  for (const auto &impl : delta_decode_impls()) {
    for (int trial = 0; trial < 50; ++trial) {
      const auto cuts = random_cuts(in.size(), rng);
      std::vector<std::uint32_t> out(in.size());
      std::uint32_t carry = 5;
      std::size_t begin = 0;
      for (std::size_t c = 0; c <= cuts.size(); ++c) {
        const std::size_t end = c < cuts.size() ? cuts[c] : in.size();
        carry = impl.fn(std::span(in).subspan(begin, end - begin),
                        std::span(out).subspan(begin, end - begin), carry);
        begin = end;
      }
      EXPECT_EQ(out, expected) << impl.name << " trial=" << trial;
    }
  }
}

#if defined(__unix__) || defined(__APPLE__)
// 输入紧贴保护页：任何越过末尾的读都会触发 SIGSEGV。
TEST(Ch06, DeltaDecodeGuardPage) {
  test::GuardedBuffer guard;
  for (const auto &impl : delta_decode_impls()) {
    for (std::size_t n = 0; n <= 40; ++n) {
      auto *p = reinterpret_cast<std::uint32_t *>(guard.tail(4 * n));
      for (std::size_t j = 0; j < n; ++j) {
        p[j] = static_cast<std::uint32_t>(j + 1);
      }
      std::vector<std::uint32_t> out(n);
      EXPECT_EQ(impl.fn({p, n}, out, 0), static_cast<std::uint32_t>(n * (n + 1) / 2))
          << impl.name << " n=" << n;
    }
  }
}
#endif

// 对 width <= 12 穷举：q 取 0..4095，分别放在低 12 位和高 12 位。
TEST(Ch06, PrefixXorExhaustiveSmallWidth) {
  for (const auto &impl : prefix_xor_impls()) {
    for (std::uint64_t q = 0; q < 4096; ++q) {
      ASSERT_EQ(impl.fn(q), prefix_xor_serial(q)) << impl.name << " q=" << q;
      ASSERT_EQ(impl.fn(q << 52), prefix_xor_serial(q << 52)) << impl.name << " q=" << q;
    }
  }
}

TEST(Ch06, PrefixXorRandomAndExamples) {
  EXPECT_EQ(prefix_xor_serial(0x24), 0x1Cu);       // bit 2、5 翻转，状态 1 覆盖 bit 2..4
  EXPECT_EQ(prefix_xor_serial(1), ~std::uint64_t{0}); // 只在 bit 0 翻转一次
  std::mt19937_64 rng(11);
  for (const auto &impl : prefix_xor_impls()) {
    for (int t = 0; t < 10000; ++t) {
      const std::uint64_t q = rng();
      ASSERT_EQ(impl.fn(q), prefix_xor_serial(q)) << impl.name << " q=" << q;
    }
  }
}

namespace {
// 逐位参考：在低 width 位上从 carry 出发累积翻转。
Prefix prefix_block_reference(std::uint64_t bits, unsigned width, bool carry) {
  std::uint64_t out = 0;
  for (unsigned i = 0; i < width; ++i) {
    carry ^= ((bits >> i) & 1) != 0;
    out |= std::uint64_t{carry} << i;
  }
  return {out, carry};
}
} // namespace

TEST(Ch06, PrefixXorBlockEdges) {
  const auto p = prefix_xor_block(0b0101, 4, false);
  EXPECT_EQ(p.bits, 0b0011u);
  EXPECT_FALSE(p.carry);
  const auto entered = prefix_xor_block(0b0101, 4, true);
  EXPECT_EQ(entered.bits, 0b1100u);
  EXPECT_TRUE(entered.carry);
  const auto odd = prefix_xor_block(0b0001, 4, false); // 奇数次翻转：高位必须被清掉
  EXPECT_EQ(odd.bits, 0b1111u);
  EXPECT_TRUE(odd.carry);
  std::mt19937_64 rng(13);
  for (const unsigned width : {0u, 1u, 2u, 31u, 63u, 64u}) {
    for (const bool carry : {false, true}) {
      for (int t = 0; t < 200; ++t) {
        // 高于 width 的位也随机置位，检查它们被忽略。
        const std::uint64_t bits = t == 0 ? 0 : t == 1 ? ~std::uint64_t{0} : rng();
        const auto got = prefix_xor_block(bits, width, carry);
        const auto want = prefix_block_reference(bits, width, carry);
        ASSERT_EQ(got.bits, want.bits) << "width=" << width << " carry=" << carry;
        ASSERT_EQ(got.carry, want.carry) << "width=" << width << " carry=" << carry;
      }
    }
  }
}

// 把 640 位的位流随机切成宽度 0..64 的块，传递 carry，拼接结果等于整体逐位计算。
TEST(Ch06, PrefixXorBlockRandomSplits) {
  std::mt19937_64 rng(17);
  std::vector<std::uint64_t> stream(10);
  for (auto &w : stream) {
    w = rng();
  }
  auto bit = [&](const std::vector<std::uint64_t> &v, std::size_t i) {
    return ((v[i / 64] >> (i % 64)) & 1) != 0;
  };
  std::vector<bool> expected(640);
  bool state = false;
  for (std::size_t i = 0; i < 640; ++i) {
    state ^= bit(stream, i);
    expected[i] = state;
  }
  for (int trial = 0; trial < 1000; ++trial) {
    std::size_t pos = 0;
    bool carry = false;
    while (pos < 640) {
      const auto width = static_cast<unsigned>(std::min<std::size_t>(rng() % 65, 640 - pos));
      std::uint64_t bits = 0;
      for (unsigned j = 0; j < width; ++j) {
        bits |= std::uint64_t{bit(stream, pos + j)} << j;
      }
      const auto p = prefix_xor_block(bits, width, carry);
      for (unsigned j = 0; j < width; ++j) {
        ASSERT_EQ(((p.bits >> j) & 1) != 0, expected[pos + j]) << "trial=" << trial;
      }
      if (width < 64) {
        ASSERT_EQ(p.bits >> width, 0u) << "trial=" << trial; // 高位为零
      }
      carry = p.carry;
      pos += width;
    }
    ASSERT_EQ(carry, expected.back()) << "trial=" << trial;
  }
}

TEST(Ch06, BracketSummaryExamples) {
  EXPECT_EQ(summarize(bytes("")), identity_summary);
  EXPECT_EQ(summarize(bytes(")(")), (Summary{0, -1}));
  EXPECT_EQ(summarize(bytes("(()")), (Summary{1, 0}));
  EXPECT_EQ(summarize(bytes("))(")), (Summary{-1, -2}));
  EXPECT_EQ(combine(Summary{1, 0}, Summary{-1, -2}), (Summary{0, -1}));
  EXPECT_EQ(combine(Summary{-1, -2}, Summary{1, 0}), (Summary{0, -2}));
  EXPECT_EQ(summarize(bytes("a(b)c")), (Summary{0, 0}));
  EXPECT_TRUE(balanced(summarize(bytes("(()())")), 0));
  EXPECT_FALSE(balanced(summarize(bytes(")(")), 0)); // 总和为 0，但第一个字节就提前闭合
  EXPECT_FALSE(balanced(summarize(bytes("(()")), 0));
  EXPECT_TRUE(balanced(summarize(bytes("))")), 2));
  // 摘要只看 '(' 与 ')'：交错的 "([)]" 与正确嵌套的 "([])" 得到同一个摘要。
  EXPECT_EQ(summarize(bytes("([)]")), summarize(bytes("([])")));
}

// 任意切成两段：两段摘要的组合等于整体摘要。再检查结合律与单位元。
TEST(Ch06, BracketSummaryComposition) {
  std::mt19937 rng(19);
  for (int t = 0; t < 1000; ++t) {
    const auto in = random_brackets(rng() % 100, rng);
    const std::size_t cut = rng() % (in.size() + 1);
    const Bytes all(in);
    const Summary a = summarize(all.first(cut));
    const Summary b = summarize(all.subspan(cut));
    ASSERT_EQ(combine(a, b), summarize(all)) << "t=" << t;
    ASSERT_EQ(combine(identity_summary, a), a);
    ASSERT_EQ(combine(a, identity_summary), a);
    const Summary c = summarize(bytes(t % 2 ? ")()" : "(("));
    ASSERT_EQ(combine(combine(a, b), c), combine(a, combine(b, c))) << "t=" << t;
  }
}

TEST(Ch06Exercise, BracketTree) {
  test::exercise([] {
    std::mt19937 rng(23);
    for (int t = 0; t < 1000; ++t) {
      const auto in = random_brackets(rng() % 200, rng);
      const auto cuts = random_cuts(in.size(), rng);
      const Summary whole = summarize(in);
      for (const Tree tree : {Tree::left, Tree::right, Tree::balanced}) {
        ASSERT_EQ(summarize_chunks(in, cuts, tree), whole)
            << "t=" << t << " tree=" << static_cast<int>(tree);
      }
    }
  });
}

TEST(Ch06Exercise, PrefixSumU8) {
  test::exercise([] {
    std::vector<std::uint8_t> small = {200, 100, 1, 0};
    std::vector<std::uint8_t> out(4);
    prefix_sum_u8_scalar(small, out);
    EXPECT_EQ(out, (std::vector<std::uint8_t>{200, 44, 45, 45})); // 300 回绕为 44
    // 64 字节全为 1：out[i] = i + 1。子块 3 的第一个输出 out[48] 必须带上前三个子块的和 48。
    const std::vector<std::uint8_t> ones(64, 1);
    std::vector<std::uint8_t> ramp(64);
    for (std::size_t i = 0; i < 64; ++i) {
      ramp[i] = static_cast<std::uint8_t>(i + 1);
    }
    std::vector<std::size_t> lengths;
    for (std::size_t n = 0; n <= 70; ++n) {
      lengths.push_back(n);
    }
    lengths.insert(lengths.end(), {128, 129, 1000});
    for (const auto &impl : prefix_sum_u8_impls()) {
      std::vector<std::uint8_t> got_ones(64);
      impl.fn(ones, got_ones);
      EXPECT_EQ(got_ones[48], 49) << impl.name;
      EXPECT_EQ(got_ones, ramp) << impl.name;
      for (const auto n : lengths) {
        const auto in = test::random_bytes(n, static_cast<std::uint32_t>(n));
        std::vector<std::uint8_t> expected(n), got(n);
        std::uint8_t sum = 0;
        for (std::size_t i = 0; i < n; ++i) {
          sum = static_cast<std::uint8_t>(sum + in[i]);
          expected[i] = sum;
        }
        impl.fn(in, got);
        EXPECT_EQ(got, expected) << impl.name << " n=" << n;
      }
    }
  });
}
