#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <bit>
#include <charconv>
#include <cstring>
#include <string>

using namespace simd;
using namespace simd::ch15;

namespace {
const unsigned char *ptr(const std::string &s) {
  return reinterpret_cast<const unsigned char *>(s.data());
}

// 独立于被测代码的参考：逐位 Horner。
std::uint64_t horner(const std::string &s) {
  std::uint64_t v = 0;
  for (const char c : s) {
    v = 10 * v + static_cast<std::uint64_t>(c - '0');
  }
  return v;
}

std::string random_digits(std::size_t n, std::mt19937_64 &rng) {
  std::string s(n, '0');
  for (auto &c : s) {
    c = static_cast<char>('0' + rng() % 10);
  }
  return s;
}

// 定长测试的输入：全 0、全 9、"12345678..." 以及固定种子的随机数字串。
std::vector<std::string> fixed_inputs(std::size_t n) {
  std::vector<std::string> v = {std::string(n, '0'), std::string(n, '9'),
                                std::string("1234567890123456").substr(0, n),
                                std::string(n - 1, '0') + "1", "1" + std::string(n - 1, '0')};
  std::mt19937_64 rng(15);
  for (int k = 0; k < 1000; ++k) {
    v.push_back(random_digits(n, rng));
  }
  return v;
}
} // namespace

TEST(Ch15, Parse8) {
  for (const auto &impl : parse8_impls()) {
    EXPECT_EQ(impl.fn(ptr("12345678")), 12345678u) << impl.name;
    for (const auto &s : fixed_inputs(8)) {
      EXPECT_EQ(impl.fn(ptr(s)), horner(s)) << impl.name << " s=" << s;
    }
  }
}

// 15.1 节的乘数表、两位数字的例子与 "12345678" 的跟踪表，逐行重算。
TEST(Ch15, SwarTraceTable) {
  EXPECT_EQ(1 + (10u << 8), 0x0A01u);
  EXPECT_EQ(1 + (100u << 16), 0x00640001u);
  EXPECT_EQ(1 + (10000ull << 32), 0x0000271000000001ull);
  EXPECT_EQ(0x0201u * 0x0A01u, 0x140C01u); // "12"：字节 1 是 12
  std::uint64_t v = load_u64_le(ptr("12345678"));
  EXPECT_EQ(v, 0x3837363534333231u);
  v -= 0x3030303030303030u;
  EXPECT_EQ(v, 0x0807060504030201u);
  v *= 0x0A01u;
  EXPECT_EQ(v, 0x4E43382D22170C01u);
  v = (v >> 8) & 0x00FF00FF00FF00FFu;
  EXPECT_EQ(v, 0x004E00380022000Cu);
  v *= 0x00640001u;
  EXPECT_EQ(v, 0x162E0D8004D2000Cu);
  v = (v >> 16) & 0x0000FFFF0000FFFFu;
  EXPECT_EQ(v, 0x0000162E000004D2u);
  v *= 0x0000271000000001u;
  EXPECT_EQ(v, 0x00BC614E000004D2u);
  EXPECT_EQ(v >> 32, 12345678u);
}

TEST(Ch15, Parse16) {
  for (const auto &impl : parse16_impls()) {
    EXPECT_EQ(impl.fn(ptr("1234567890123456")), 1234567890123456u) << impl.name;
    EXPECT_EQ(impl.fn(ptr("9999999999999999")), 9999999999999999u) << impl.name;
    for (const auto &s : fixed_inputs(16)) {
      EXPECT_EQ(impl.fn(ptr(s)), horner(s)) << impl.name << " s=" << s;
    }
  }
}

#if defined(__unix__) || defined(__APPLE__)
// 定长函数只读 8 / 16 个字节：输入贴着保护页放置。
TEST(Ch15, FixedWidthGuardPage) {
  test::GuardedBuffer guard;
  unsigned char *p8 = guard.tail(8);
  std::memcpy(p8, "87654321", 8);
  for (const auto &impl : parse8_impls()) {
    EXPECT_EQ(impl.fn(p8), 87654321u) << impl.name;
  }
  unsigned char *p16 = guard.tail(16);
  std::memcpy(p16, "8765432112345678", 16);
  for (const auto &impl : parse16_impls()) {
    EXPECT_EQ(impl.fn(p16), 8765432112345678u) << impl.name;
  }
}
#endif

// 以 "00000000" 与 "99999999" 为底，把每个位置换成全部 256 个字节值。
// 前者让 under 项在相邻字节上最容易借位，后者让 over 项最容易进位。
TEST(Ch15, SwarDigitCheckSingleByte) {
  for (const char base : {'0', '9'}) {
    for (std::size_t pos = 0; pos < 8; ++pos) {
      for (unsigned x = 0; x < 256; ++x) {
        unsigned char s[8];
        std::memset(s, base, 8);
        s[pos] = static_cast<unsigned char>(x);
        const bool digit = x >= '0' && x <= '9';
        EXPECT_EQ(all_digits8_swar(s), digit) << "base=" << base << " pos=" << pos << " x=" << x;
        // 更高的字节可能被进位或借位误标，最低置位必须恰好在 pos。
        const std::uint64_t bits = nondigit_bits_swar(load_u64_le(s));
        if (!digit) {
          EXPECT_EQ(std::countr_zero(bits), 8 * static_cast<int>(pos) + 7)
              << "base=" << base << " pos=" << pos << " x=" << x;
        }
      }
    }
  }
}

// 多个非法字节时，高位字节可能被进位或借位污染，但最低置位仍是第一个非数字字节。
TEST(Ch15, SwarDigitCheckFirstInvalid) {
  const auto noise = test::random_bytes(8 * 4000, 0x1515);
  for (std::size_t k = 0; k < 4000; ++k) {
    unsigned char s[8];
    for (std::size_t i = 0; i < 8; ++i) {
      const std::uint8_t r = noise[8 * k + i];
      s[i] = r < 200 ? static_cast<unsigned char>('0' + r % 10) : r; // 约 78% 是数字
    }
    std::size_t first = 8;
    for (std::size_t i = 0; i < 8; ++i) {
      if (s[i] < '0' || s[i] > '9') {
        first = i;
        break;
      }
    }
    const std::uint64_t bits = nondigit_bits_swar(load_u64_le(s));
    EXPECT_EQ(bits == 0, first == 8) << "k=" << k;
    if (bits != 0) {
      EXPECT_EQ(static_cast<std::size_t>(std::countr_zero(bits)) / 8, first) << "k=" << k;
    }
  }
}

TEST(Ch15, ParseU64Boundaries) {
  const std::optional<std::uint64_t> none;
  const std::pair<std::string, std::optional<std::uint64_t>> cases[] = {
      {"18446744073709551615", kU64Max},
      {"18446744073709551614", kU64Max - 1},
      {"18446744073709551616", none},  // MAX + 1
      {"99999999999999999999", none},  // 20 位但超过 MAX
      {"184467440737095516150", none}, // 多一位的 MAX
      // 前面补 4 个 0 后共 24 位，第三组之前 v 恰为 MAX / 10^8，检查 10^8 基数的相等分支。
      {"000018446744073709551615", kU64Max},
      {"000018446744073709551616", none},
      {"000018446744073800000000", none}, // 第三组之前 v = MAX / 10^8 + 1
      {"0", 0},
      {"00000000", 0},
      {std::string(25, '0') + "1", 1}, // 前导零超过 20 位
      {std::string(30, '0') + "18446744073709551615", kU64Max},
      {"", none},
      {"+1", none},
      {"-1", none},
      {"12x", none},
      {"1234567x", none},
      {"12345678x", none},
      {"1234567812345678 ", none},
      {"x2345678", none},
  };
  for (const auto &impl : parse_u64_impls()) {
    for (const auto &[s, expected] : cases) {
      EXPECT_EQ(impl.fn(bytes(s)), expected) << impl.name << " s=\"" << s << '"';
    }
  }
}

// 长度 1..20 的随机数：std::to_string 往返，并加 0..9 个前导零。
TEST(Ch15, ParseU64RoundTrip) {
  std::mt19937_64 rng(1515);
  for (const auto &impl : parse_u64_impls()) {
    std::uint64_t low = 0; // 恰好 len 位的数落在 [low, high]
    for (std::size_t len = 1; len <= 20; ++len) {
      const std::uint64_t high = len < 20 ? 10 * std::max<std::uint64_t>(low, 1) - 1 : kU64Max;
      for (int k = 0; k < 50; ++k) {
        const std::uint64_t x = low + rng() % (high - low + 1);
        const std::string s = std::to_string(x);
        EXPECT_EQ(impl.fn(bytes(s)), x) << impl.name << " s=" << s;
        const std::string padded = std::string(k % 10, '0') + s;
        EXPECT_EQ(impl.fn(bytes(padded)), x) << impl.name << " s=" << padded;
      }
      low = high + 1;
    }
  }
}

// 与 std::from_chars 差分：随机长度、随机插入非数字字节。
TEST(Ch15, ParseU64MatchesFromChars) {
  std::mt19937_64 rng(77);
  for (const auto &impl : parse_u64_impls()) {
    for (int k = 0; k < 3000; ++k) {
      std::string s = random_digits(rng() % 26, rng);
      if (!s.empty() && rng() % 3 == 0) {
        s[rng() % s.size()] = static_cast<char>(rng() % 256);
      }
      std::uint64_t value = 0;
      const auto [end, ec] = std::from_chars(s.data(), s.data() + s.size(), value);
      const bool ok = !s.empty() && ec == std::errc{} && end == s.data() + s.size();
      const auto got = impl.fn(bytes(s));
      EXPECT_EQ(got.has_value(), ok) << impl.name << " s=" << s;
      if (ok && got) {
        EXPECT_EQ(*got, value) << impl.name << " s=" << s;
      }
    }
  }
}

#if defined(__unix__) || defined(__APPLE__)
// parse_u64_fast 按 8 字节读取：长度 1..24 的输入贴着保护页，读越过末尾就会崩溃。
TEST(Ch15, ParseU64GuardPage) {
  test::GuardedBuffer guard;
  const std::string digits = "123456789012345678901234";
  for (const auto &impl : parse_u64_impls()) {
    for (std::size_t n = 1; n <= digits.size(); ++n) {
      unsigned char *p = guard.tail(n);
      std::memcpy(p, digits.data(), n);
      const auto expected = parse_u64_scalar(bytes(digits.substr(0, n)));
      EXPECT_EQ(impl.fn(Bytes(p, n)), expected) << impl.name << " n=" << n;
    }
  }
}
#endif

TEST(Ch15Exercise, ParseU64Stop) {
  test::exercise([] {
    const std::pair<std::string, Parsed> cases[] = {
        {"", {0, 0, ParseError::empty}},
        {"x", {0, 0, ParseError::invalid}},
        {"+1", {0, 0, ParseError::invalid}},
        {"-1", {0, 0, ParseError::invalid}},
        {"0", {0, 1, ParseError::none}},
        {"12x", {12, 2, ParseError::none}},
        {"007,", {7, 3, ParseError::none}},
        {"12345678,9", {12345678, 8, ParseError::none}},
        {"1234567890123x", {1234567890123, 13, ParseError::none}},
        {"18446744073709551615", {kU64Max, 20, ParseError::none}},
        {"18446744073709551615 ", {kU64Max, 20, ParseError::none}},
        {"18446744073709551616", {0, 20, ParseError::overflow}},
        {"184467440737095516150x", {0, 21, ParseError::overflow}},
        {std::string(25, '0') + "1]", {1, 26, ParseError::none}},
    };
    for (const auto &impl : parse_u64_stop_impls()) {
      for (const auto &[s, expected] : cases) {
        EXPECT_EQ(impl.fn(bytes(s)), expected) << impl.name << " s=\"" << s << '"';
      }
      // 与 std::from_chars 差分：停止位置与溢出判定都要一致。
      std::mt19937_64 rng(99);
      for (int k = 0; k < 2000; ++k) {
        std::string s = random_digits(1 + rng() % 25, rng);
        if (rng() % 2 == 0) {
          s[rng() % s.size()] = static_cast<char>(rng() % 256);
        }
        std::uint64_t value = 0;
        const auto [end, ec] = std::from_chars(s.data(), s.data() + s.size(), value);
        const auto got = impl.fn(bytes(s));
        if (ec == std::errc::invalid_argument) {
          EXPECT_EQ(got, (Parsed{0, 0, ParseError::invalid})) << impl.name << " s=" << s;
          continue;
        }
        const auto consumed = static_cast<std::size_t>(end - s.data());
        const Parsed want = ec == std::errc{} ? Parsed{value, consumed, ParseError::none}
                                              : Parsed{0, consumed, ParseError::overflow};
        EXPECT_EQ(got, want) << impl.name << " s=" << s;
      }
    }
  });
}

TEST(Ch15Exercise, Parse8Batch) {
  test::exercise([] {
    std::mt19937_64 rng(64);
    std::vector<std::string> inputs = {std::string(64, '0'), std::string(64, '9')};
    for (int k = 0; k < 200; ++k) {
      inputs.push_back(random_digits(64, rng));
    }
    for (const auto &impl : parse8_batch_impls()) {
      for (const auto &s : inputs) {
        const Batch8 got = impl.fn(ptr(s));
        for (std::size_t k = 0; k < 8; ++k) {
          EXPECT_EQ(got[k], horner(s.substr(8 * k, 8))) << impl.name << " s=" << s << " k=" << k;
        }
      }
    }
  });
}
