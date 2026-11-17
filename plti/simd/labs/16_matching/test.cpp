#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <cstdio>
#include <random>
#include <string>

using namespace simd;
using namespace simd::ch16;

namespace {
// 覆盖空模式、不验证的短模式（1、2）、需要验证的最短模式（3），以及 Shift-And 的上界 64 前后。
const std::size_t pattern_lengths[] = {0, 1, 2, 3, 4, 16, 63, 64, 65};

std::vector<std::uint8_t> repeat(std::uint8_t c, std::size_t n) { return std::vector(n, c); }

// 字母表 {a, b} 上的随机文本。
std::vector<std::uint8_t> binary_text(std::size_t n, std::uint32_t seed) {
  std::mt19937 rng(seed);
  std::vector<std::uint8_t> v(n);
  for (auto &x : v) {
    x = static_cast<std::uint8_t>('a' + rng() % 2);
  }
  return v;
}

Bytes slice(const std::vector<std::uint8_t> &v, std::size_t pos, std::size_t len) {
  return Bytes(v).subspan(pos, len);
}

// 每个实现（以及 m <= 64 时的 Shift-And）都与标量参考一致。
void check_all(Bytes text, Bytes pattern, const std::string &what) {
  const auto expected = find_all_scalar(text, pattern);
  for (const auto &impl : find_all_impls()) {
    EXPECT_EQ(impl.fn(text, pattern), expected)
        << impl.name << " " << what << " n=" << text.size() << " m=" << pattern.size();
  }
  if (pattern.size() <= 64) {
    EXPECT_EQ(find_all_shift_and(text, pattern), expected)
        << "shift_and " << what << " n=" << text.size() << " m=" << pattern.size();
  }
}
} // namespace

TEST(Ch16, Examples) {
  const auto ex = [](std::string_view t, std::string_view p) {
    return find_all_scalar(bytes(t), bytes(p));
  };
  using V = std::vector<std::size_t>;
  EXPECT_EQ(ex("aaaa", "aa"), (V{0, 1, 2}));
  EXPECT_EQ(ex("ababa", "aba"), (V{0, 2}));
  EXPECT_EQ(ex("", ""), (V{0}));
  EXPECT_EQ(ex("abc", ""), (V{0, 1, 2, 3}));
  EXPECT_EQ(ex("ab", "abc"), V{});
  EXPECT_EQ(ex("abc", "abc"), (V{0}));
  // 16.2 节的表：首尾偏移下候选是起点 3 与 5，只有 3 是匹配。
  EXPECT_EQ(prefilter_candidates(bytes("abracadabra"), bytes("aca"), 0, 2), 2u);
  EXPECT_EQ(ex("abracadabra", "aca"), (V{3}));
  for (const auto &[t, p] : {std::pair{"aaaa", "aa"}, {"ababa", "aba"}, {"", ""}, {"abc", ""},
                             {"ab", "abc"}, {"", "a"}, {"abc", "abc"}, {"abracadabra", "aca"}}) {
    check_all(bytes(t), bytes(p), std::string(t) + "/" + p);
  }
}

// 16.6 节手算的 D 序列：p = "aba"，text = "ababa"。
TEST(Ch16, ShiftAndTrace) {
  const std::uint64_t Ma = 0b101, Mb = 0b010;
  const char text[] = "ababa";
  const std::uint64_t expected[] = {0b001, 0b010, 0b101, 0b010, 0b101};
  std::uint64_t D = 0;
  for (int k = 0; k < 5; ++k) {
    D = ((D << 1) | 1) & (text[k] == 'a' ? Ma : Mb);
    EXPECT_EQ(D, expected[k]) << "k=" << k;
  }
  // 省掉 OR 1 时 D 从 0 出发永远是 0。
  std::uint64_t E = 0;
  for (int k = 0; k < 5; ++k) {
    E = (E << 1) & (text[k] == 'a' ? Ma : Mb);
  }
  EXPECT_EQ(E, 0u);
}

TEST(Ch16, EnglishText) {
  const auto text = english_like_text(5000);
  for (const std::size_t m : pattern_lengths) {
    for (const std::size_t pos : {0u, 777u, 2500u, 4000u}) {
      check_all(text, slice(text, pos, m), "english@" + std::to_string(pos));
    }
  }
  for (const char *p : {"the ", " the", ", ", ".\n", "zzz", "people", "question number"}) {
    check_all(text, bytes(p), p);
  }
}

TEST(Ch16, BinaryAlphabet) {
  const auto text = binary_text(3000, 7);
  for (const std::size_t m : pattern_lengths) {
    check_all(text, slice(text, 1234, m), "binary substring");
    const auto random_pattern = binary_text(m, static_cast<std::uint32_t>(m));
    check_all(text, random_pattern, "binary random");
  }
}

// 全相同字符：每个起点都是候选。n = 3000 时 3 <= m <= 64 都会触发回退（16.5 节的阈值）。
TEST(Ch16, AllSameByte) {
  for (const std::size_t n : {100u, 3000u}) {
    const auto text = repeat('a', n);
    for (const std::size_t m : pattern_lengths) {
      const auto pattern = repeat('a', m);
      EXPECT_EQ(find_all_scalar(text, pattern).size(), m <= n ? n - m + 1 : 0);
      check_all(text, pattern, "all a");
      // 中间一个 'b'：首尾仍是 'a'，每个起点都是候选，但没有匹配。
      if (m >= 3) {
        auto mid = pattern;
        mid[m / 2] = 'b';
        EXPECT_TRUE(find_all_scalar(text, mid).empty());
        check_all(text, mid, "a..b..a");
      }
    }
  }
  // 回退发生在文本中间：类英文、全 'a'、类英文。回退之后的匹配仍要找到。
  auto mixed = english_like_text(2000);
  mixed.resize(5000, 'a');
  const auto suffix = english_like_text(1000, 9);
  mixed.insert(mixed.end(), suffix.begin(), suffix.end());
  for (const char *p : {"aaaaaaaaaaaaaaaa", "the", "aaaa the", "and "}) {
    check_all(mixed, bytes(p), std::string("mixed ") + p);
  }
  // 周期为 2 的重叠匹配。
  std::vector<std::uint8_t> abab(1000);
  for (std::size_t i = 0; i < abab.size(); ++i) {
    abab[i] = static_cast<std::uint8_t>(i % 2 ? 'b' : 'a');
  }
  check_all(abab, bytes("abab"), "abab");
  check_all(abab, slice(abab, 0, 64), "abab64");
}

// 匹配落在 16 与 64 的块边界前后，以及最后一个合法起点。
TEST(Ch16, BlockBoundaries) {
  const std::size_t n = 200;
  for (const std::size_t m : {1u, 2u, 3u, 5u, 17u, 64u, 65u}) {
    std::vector<std::uint8_t> pattern(m);
    for (std::size_t j = 0; j < m; ++j) {
      pattern[j] = static_cast<std::uint8_t>('A' + j % 26);
    }
    for (const std::size_t pos : {0u, 14u, 15u, 16u, 17u, 62u, 63u, 64u, 65u, 127u, 128u, 129u,
                                  static_cast<unsigned>(n - m)}) {
      auto text = repeat('x', n);
      std::copy(pattern.begin(), pattern.end(), text.begin() + static_cast<std::ptrdiff_t>(pos));
      EXPECT_EQ(find_all_scalar(text, pattern), std::vector<std::size_t>{pos});
      check_all(text, pattern, "pos=" + std::to_string(pos));
    }
  }
}

// 16.5 节手算的触发点：全 'a' 输入上 AVX-512 每块 64 个候选，k 块之后 candidates = scanned = 64k。
TEST(Ch16, FallbackThreshold) {
  const auto after = [](std::size_t k, std::size_t m) {
    return should_fallback(64 * k, m, 64 * k);
  };
  EXPECT_FALSE(after(2, 16));   // 代价 4096，阈值 4608
  EXPECT_TRUE(after(3, 16));    // 代价 6144，阈值 4864
  EXPECT_FALSE(after(4, 4));    // 代价与阈值都是 5120
  EXPECT_TRUE(after(5, 4));     // 代价 6400，阈值 5376
  EXPECT_FALSE(after(100, 65)); // m > 64 时没有回退
}

// 每 KB 候选数（偏移 a = 0，b = m - 1）：类英文文本与全相同字符。正文 16.5 节引用这些数。
TEST(Ch16, CandidateDensity) {
  const std::size_t n = 1 << 16;
  const auto english = english_like_text(n);
  const auto same = repeat('a', n);
  struct Case {
    std::size_t m, candidates, matches;
  };
  for (const Case &c : {Case{4, 962, 165}, Case{16, 702, 1}}) {
    const std::size_t m = c.m;
    const Bytes p = slice(english, 1000, m); // m = 4 时是 "and "，m = 16 时是 "and from on had "
    const std::size_t en = prefilter_candidates(english, p, 0, m - 1);
    const std::size_t adv = prefilter_candidates(same, repeat('a', m), 0, m - 1);
    std::printf("m=%zu pattern=\"%.*s\" english: %.2f candidates/KB, %.2f matches/KB; "
                "all-a: %.2f candidates/KB\n",
                m, static_cast<int>(m), reinterpret_cast<const char *>(p.data()), en / 64.0,
                static_cast<double>(find_all_scalar(english, p).size()) / 64.0, adv / 64.0);
    EXPECT_EQ(en, c.candidates);
    EXPECT_EQ(find_all_scalar(english, p).size(), c.matches);
    EXPECT_EQ(adv, n - m + 1); // 每个合法起点都是候选
  }
}

#if defined(__unix__) || defined(__APPLE__)
// text 末尾紧贴不可访问页。整块 load 若越过第 n 个字节，进程收到 SIGSEGV。
TEST(Ch16, GuardPage) {
  test::GuardedBuffer guard;
  for (std::size_t n = 0; n <= 140; ++n) {
    std::uint8_t *p = guard.tail(n);
    const auto fill = binary_text(n, static_cast<std::uint32_t>(n));
    std::copy(fill.begin(), fill.end(), p);
    const Bytes text(p, n);
    for (const std::size_t m : {0u, 1u, 2u, 3u, 5u, 16u, 17u, 64u, 65u}) {
      // m <= n 时取 text 的最后 m 个字节作模式，匹配恰好结束在页边界上。
      const auto pattern = m <= n ? std::vector<std::uint8_t>(p + n - m, p + n) : repeat('a', m);
      check_all(text, pattern, "guard");
    }
  }
}
#endif

namespace {
// 按定义逐模式逐起点比较，再按 (offset, pattern) 排序。
std::vector<Match> naive_multi(Bytes text, std::span<const Bytes> patterns) {
  std::vector<Match> out;
  for (std::size_t i = 0; i < text.size(); ++i) {
    for (std::size_t k = 0; k < patterns.size(); ++k) {
      const Bytes p = patterns[k];
      if (i + p.size() <= text.size() && std::equal(p.begin(), p.end(), text.begin() + i)) {
        out.push_back({i, k});
      }
    }
  }
  return out;
}

void check_multi(Bytes text, std::span<const Bytes> patterns, const std::string &what) {
  const auto expected = naive_multi(text, patterns);
  EXPECT_EQ(multi_find_scalar(text, patterns), expected) << "scalar " << what;
  EXPECT_EQ(multi_find_native(text, patterns), expected) << "native " << what;
}
} // namespace

TEST(Ch16Exercise, MultiPattern) {
  test::exercise([] {
    const auto english = english_like_text(3000);
    const std::vector<Bytes> en = {slice(english, 100, 16), bytes("the"), bytes(" "),
                                   slice(english, 2000, 9)};
    for (std::size_t k = 1; k <= 4; ++k) {
      check_multi(english, std::span(en).first(k), "english k=" + std::to_string(k));
    }
    // 互相重叠的模式：同一个起点上有多个模式匹配。
    const auto same = repeat('a', 300);
    const auto a16 = repeat('a', 16);
    const std::vector<Bytes> overlap = {bytes("aa"), bytes("a"), a16, bytes("aaaa")};
    for (const std::size_t n : {0u, 1u, 15u, 16u, 17u, 63u, 64u, 65u, 80u, 300u}) {
      check_multi(slice(same, 0, n), overlap, "all a n=" + std::to_string(n));
    }
    const auto bin = binary_text(1000, 3);
    const std::vector<Bytes> bp = {bytes("ab"), bytes("bba"), slice(bin, 500, 16)};
    check_multi(bin, bp, "binary");
#if defined(__unix__) || defined(__APPLE__)
    test::GuardedBuffer guard;
    for (std::size_t n = 0; n <= 100; ++n) {
      std::uint8_t *p = guard.tail(n);
      const auto fill = binary_text(n, static_cast<std::uint32_t>(n));
      std::copy(fill.begin(), fill.end(), p);
      check_multi(Bytes(p, n), bp, "guard n=" + std::to_string(n));
    }
#endif
  });
}

TEST(Ch16Exercise, RareByteOffsets) {
  test::exercise([] {
    using P = std::pair<std::size_t, std::size_t>;
    EXPECT_EQ(rare_byte_offsets(bytes("the quick")), (P{4, 8})); // 'q' 1，'k' 6
    EXPECT_EQ(rare_byte_offsets(bytes("people")), (P{0, 3}));    // 两个 'p' 都是 15
    EXPECT_EQ(rare_byte_offsets(bytes("aaaa")), (P{0, 1}));      // 全部相同，取较小下标
    EXPECT_EQ(rare_byte_offsets(bytes("x")), (P{0, 0}));
    // 16.5 节的候选数（长度 1<<16 的类英文文本）。罕见字节偏移不总是更少：
    // "there is" 中的 'h' 与 'r' 在 "there"、"her" 等词中同时出现。
    const auto text = english_like_text(1 << 16);
    struct Case {
      const char *s;
      P offsets;
      std::size_t rare, ends;
    };
    for (const Case &c : {Case{"the market", {4, 7}, 196, 338},
                          Case{"and from on had ", {4, 7}, 217, 702},
                          Case{"there is", {1, 3}, 399, 237}}) {
      const Bytes p = bytes(c.s);
      const auto offsets = rare_byte_offsets(p);
      EXPECT_EQ(offsets, c.offsets) << c.s;
      EXPECT_EQ(prefilter_candidates(text, p, offsets.first, offsets.second), c.rare) << c.s;
      EXPECT_EQ(prefilter_candidates(text, p, 0, p.size() - 1), c.ends) << c.s;
    }
  });
}
