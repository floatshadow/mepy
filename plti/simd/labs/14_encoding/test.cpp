#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <cstring>
#include <string>
#include <string_view>

using namespace simd;
using namespace simd::ch14;

namespace {
using ByteVec = std::vector<std::uint8_t>;
constexpr std::string_view kAlphabet =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

// 测试内独立的参考：hex 字符集合与值都直接查字符串，不复用被测代码。
int hex_ref(std::uint8_t c) {
  const std::size_t lower = std::string_view("0123456789abcdef").find(static_cast<char>(c));
  const std::size_t upper = std::string_view("0123456789ABCDEF").find(static_cast<char>(c));
  if (c != 0 && lower != std::string_view::npos) {
    return static_cast<int>(lower);
  }
  if (c != 0 && upper != std::string_view::npos) {
    return static_cast<int>(upper);
  }
  return -1;
}

// 大小写由 seed 决定，两种都覆盖。
std::string hex_encode_ref(Bytes in, std::uint32_t seed) {
  const auto coin = test::random_bytes(in.size(), seed);
  std::string s;
  for (std::size_t i = 0; i < in.size(); ++i) {
    const std::string_view digits = coin[i] & 1 ? "0123456789ABCDEF" : "0123456789abcdef";
    s += digits[in[i] >> 4];
    s += digits[in[i] & 15];
  }
  return s;
}

std::string base64_encode_ref(Bytes in) {
  std::string s;
  std::size_t i = 0;
  for (; in.size() - i >= 3; i += 3) {
    const std::uint32_t v = in[i] << 16 | in[i + 1] << 8 | in[i + 2];
    s += {kAlphabet[v >> 18], kAlphabet[v >> 12 & 63], kAlphabet[v >> 6 & 63], kAlphabet[v & 63]};
  }
  if (in.size() - i == 1) {
    const std::uint32_t v = in[i] << 16;
    s += {kAlphabet[v >> 18], kAlphabet[v >> 12 & 63], '=', '='};
  } else if (in.size() - i == 2) {
    const std::uint32_t v = in[i] << 16 | in[i + 1] << 8;
    s += {kAlphabet[v >> 18], kAlphabet[v >> 12 & 63], kAlphabet[v >> 6 & 63], '='};
  }
  return s;
}

Bytes view(const std::string &s) { return bytes(s); }
} // namespace

// ---- Hex ----

TEST(Ch14, HexHandExamples) {
  for (const auto &impl : decode_hex_impls()) {
    EXPECT_EQ(impl.fn(bytes("C3a9")), ByteVec({0xC3, 0xA9})) << impl.name;
    EXPECT_EQ(impl.fn(bytes("")), ByteVec{}) << impl.name;
    EXPECT_EQ(impl.fn(bytes("0")), std::nullopt) << impl.name;
    EXPECT_EQ(impl.fn(bytes("0g")), std::nullopt) << impl.name;
  }
}

// 全部 256×256 个字符对，各放进 128 字符输入的一个偶数位置，使向量路径的每个 lane 都被覆盖。
TEST(Ch14, HexAllCharPairs) {
  for (const auto &impl : decode_hex_impls()) {
    std::string s(128, '0');
    for (unsigned pair = 0; pair < 65536; ++pair) {
      const std::size_t p = 2 * (pair % 64);
      s[p] = static_cast<char>(pair >> 8);
      s[p + 1] = static_cast<char>(pair & 255);
      const int hi = hex_ref(static_cast<std::uint8_t>(pair >> 8));
      const int lo = hex_ref(static_cast<std::uint8_t>(pair & 255));
      const auto got = impl.fn(view(s));
      if (hi < 0 || lo < 0) {
        EXPECT_EQ(got, std::nullopt) << impl.name << " pair=" << pair;
      } else {
        ByteVec expected(64, 0);
        expected[p / 2] = static_cast<std::uint8_t>(hi * 16 + lo);
        EXPECT_EQ(got, expected) << impl.name << " pair=" << pair;
      }
      s[p] = s[p + 1] = '0';
    }
  }
}

TEST(Ch14, HexRandomLengthsAndOddLengths) {
  for (const auto &impl : decode_hex_impls()) {
    for (std::size_t n = 0; n <= 100; ++n) {
      const auto data = test::random_bytes(n, static_cast<std::uint32_t>(n));
      const std::string s = hex_encode_ref(data, static_cast<std::uint32_t>(n + 1000));
      EXPECT_EQ(impl.fn(view(s)), data) << impl.name << " n=" << n;
      EXPECT_EQ(impl.fn(view(s + "0")), std::nullopt) << impl.name << " n=" << n;
      if (n > 0) {
        EXPECT_EQ(impl.fn(view(s).first(2 * n - 1)), std::nullopt) << impl.name << " n=" << n;
      }
    }
  }
}

// 每个位置注入一个非法字符：200 个字符覆盖向量块与标量尾部。
TEST(Ch14, HexRejectsInvalidAtEveryPosition) {
  const auto data = test::random_bytes(100, 14);
  const std::string valid = hex_encode_ref(data, 15);
  const std::uint8_t bad[] = {'/', ':', '@', 'G', '`', 'g', 0x00, 0xB0, 0xC1, 0xE1, 0xFF};
  for (const auto &impl : decode_hex_impls()) {
    for (std::size_t p = 0; p < valid.size(); ++p) {
      for (const std::uint8_t b : bad) {
        std::string s = valid;
        s[p] = static_cast<char>(b);
        EXPECT_EQ(impl.fn(view(s)), std::nullopt) << impl.name << " p=" << p << " b=" << int{b};
      }
    }
  }
}

#if defined(__unix__) || defined(__APPLE__)
TEST(Ch14, HexGuardPage) {
  test::GuardedBuffer guard;
  for (const auto &impl : decode_hex_impls()) {
    for (std::size_t n = 0; n <= 100; ++n) {
      const auto data = test::random_bytes(n, 7);
      const std::string s = hex_encode_ref(data, 8);
      std::uint8_t *p = guard.tail(s.size());
      std::copy(s.begin(), s.end(), p);
      EXPECT_EQ(impl.fn(Bytes(p, s.size())), data) << impl.name << " n=" << n;
    }
  }
}
#endif

// ---- 乘加常量 ----

// 14.2 与 14.6 节的乘加常量：按地址顺序写出的乘数字节，按本机（小端）字节序读成整数。
TEST(Ch14, MultiplyAddConstants) {
  const std::uint8_t hex_weights[2] = {16, 1};     // v[2k] 乘 16，v[2k + 1] 乘 1
  const std::uint8_t merge_ab[4] = {64, 1, 64, 1}; // a、b、c、d 依次乘 64、1、64、1
  const std::uint16_t merge_abcd[2] = {4096, 1};   // ab 乘 4096，cd 乘 1
  std::uint16_t w16 = 0;
  std::uint32_t w32 = 0;
  std::memcpy(&w16, hex_weights, sizeof w16);
  EXPECT_EQ(w16, std::uint16_t{0x0110});
  std::memcpy(&w32, merge_ab, sizeof w32);
  EXPECT_EQ(w32, 0x01400140u);
  std::memcpy(&w32, merge_abcd, sizeof w32);
  EXPECT_EQ(w32, 0x00011000u);
}

// ---- Base64 ----

TEST(Ch14, Base64HandExamples) {
  for (const auto &impl : decode_base64_impls()) {
    EXPECT_EQ(impl.fn(bytes("TWFu")), ByteVec({'M', 'a', 'n'})) << impl.name;
    EXPECT_EQ(impl.fn(bytes("")), ByteVec{}) << impl.name;
    EXPECT_EQ(impl.fn(bytes("QQ==")), ByteVec({'A'})) << impl.name;
    EXPECT_EQ(impl.fn(bytes("QUI=")), ByteVec({'A', 'B'})) << impl.name;
    EXPECT_EQ(impl.fn(bytes("TQ==")), ByteVec({'M'})) << impl.name;
    EXPECT_EQ(impl.fn(bytes("TWE=")), ByteVec({'M', 'a'})) << impl.name;
    // 非 canonical pad bits：R = 17 的低 4 位为 1，J = 9 的低 2 位为 1。
    EXPECT_EQ(impl.fn(bytes("QR==")), std::nullopt) << impl.name;
    EXPECT_EQ(impl.fn(bytes("QUJ=")), std::nullopt) << impl.name;
    for (const char *s : {"Q", "QQ", "QQ=", "QQ===", "Q===", "====", "Q=Q=", "QQ=A", "QQ==QQ=="}) {
      EXPECT_EQ(impl.fn(bytes(s)), std::nullopt) << impl.name << " " << s;
    }
  }
}

// 末组的 pad bits：逐个尝试 256 个字节值。
TEST(Ch14, Base64PadBitsExhaustive) {
  for (const auto &impl : decode_base64_impls()) {
    for (unsigned x = 0; x < 256; ++x) {
      const std::size_t v = kAlphabet.find(static_cast<char>(x));
      const bool letter = x != 0 && v != std::string_view::npos;
      std::string two = "Q?==", one = "QU?=";
      two[1] = one[2] = static_cast<char>(x);
      EXPECT_EQ(impl.fn(view(two)).has_value(), letter && (v & 15) == 0) << impl.name << " x=" << x;
      EXPECT_EQ(impl.fn(view(one)).has_value(), letter && (v & 3) == 0) << impl.name << " x=" << x;
    }
  }
}

// 全部 1 字节与 2 字节输入。前面加 48 字节，使编码先经过一个完整的 64 字符向量块。
TEST(Ch14, Base64AllOneAndTwoByteTails) {
  const auto prefix = test::random_bytes(48, 21);
  for (const auto &impl : decode_base64_impls()) {
    ByteVec data = prefix;
    for (unsigned x = 0; x < 256 + 65536; ++x) {
      data.resize(48);
      if (x < 256) {
        data.push_back(static_cast<std::uint8_t>(x));
      } else {
        data.push_back(static_cast<std::uint8_t>((x - 256) >> 8));
        data.push_back(static_cast<std::uint8_t>(x & 255));
      }
      const std::string s = base64_encode_ref(data);
      EXPECT_EQ(impl.fn(view(s)), data) << impl.name << " x=" << x;
    }
  }
}

TEST(Ch14, Base64RandomLengths) {
  for (const auto &impl : decode_base64_impls()) {
    for (std::size_t n = 0; n <= 300; ++n) {
      const auto data = test::random_bytes(n, static_cast<std::uint32_t>(n + 3));
      EXPECT_EQ(impl.fn(view(base64_encode_ref(data))), data) << impl.name << " n=" << n;
    }
    const auto big = test::random_bytes(3000, 99);
    EXPECT_EQ(impl.fn(view(base64_encode_ref(big))), big) << impl.name;
  }
}

// 字母表循环平移 64 次：每个字符在向量块的每个位置都出现一次。
TEST(Ch14, Base64EveryCharAtEveryPosition) {
  for (const auto &impl : decode_base64_impls()) {
    for (std::size_t k = 0; k < 64; ++k) {
      std::string s(68, ' ');
      for (std::size_t j = 0; j < s.size(); ++j) {
        s[j] = kAlphabet[(j + k) % 64];
      }
      const auto got = impl.fn(view(s));
      ASSERT_TRUE(got.has_value()) << impl.name << " k=" << k;
      EXPECT_EQ(base64_encode_ref(*got), s) << impl.name << " k=" << k;
    }
  }
}

// 逐位置替换为非法字符或 '='。只有末两个位置换成 '=' 时可能仍合法，此时结果必须重新编码回 s。
TEST(Ch14, Base64RejectsCorruption) {
  const std::uint8_t bad[] = {'=', '-', '_', ' ', '\n', '.', '@', '[', '`',
                              '{', 0x00, 0x7F, 0x80, 0xC1, 0xFF};
  for (const std::size_t n : {100, 101, 102}) { // 末组依次是 xx==、xxx=、无 padding
    const std::string valid = base64_encode_ref(test::random_bytes(n, 5));
    for (const auto &impl : decode_base64_impls()) {
      for (std::size_t p = 0; p < valid.size(); ++p) {
        for (const std::uint8_t b : bad) {
          std::string s = valid;
          s[p] = static_cast<char>(b);
          const auto got = impl.fn(view(s));
          if (b != '=' || p + 2 < s.size()) {
            EXPECT_EQ(got, std::nullopt) << impl.name << " n=" << n << " p=" << p << " b=" << +b;
          } else {
            EXPECT_EQ(got, decode_base64_scalar(view(s))) << impl.name << " n=" << n << " p=" << p;
            if (got) {
              EXPECT_EQ(base64_encode_ref(*got), s) << impl.name << " n=" << n << " p=" << p;
            }
          }
        }
      }
    }
  }
}

#if defined(__unix__) || defined(__APPLE__)
TEST(Ch14, Base64GuardPage) {
  test::GuardedBuffer guard;
  for (const auto &impl : decode_base64_impls()) {
    for (std::size_t n = 0; n <= 200; ++n) {
      const auto data = test::random_bytes(n, 11);
      const std::string s = base64_encode_ref(data);
      std::uint8_t *p = guard.tail(s.size());
      std::copy(s.begin(), s.end(), p);
      EXPECT_EQ(impl.fn(Bytes(p, s.size())), data) << impl.name << " n=" << n;
    }
  }
}
#endif

// ---- 练习 ----

TEST(Ch14Exercise, EncodeHex) {
  test::exercise([] {
    ByteVec all(256);
    std::string expected;
    for (unsigned x = 0; x < 256; ++x) {
      all[x] = static_cast<std::uint8_t>(x);
      expected += "0123456789abcdef"[x >> 4];
      expected += "0123456789abcdef"[x & 15];
    }
    for (const auto &impl : encode_hex_impls()) {
      std::string out(512, '?');
      impl.fn(all, MutableBytes(reinterpret_cast<std::uint8_t *>(out.data()), out.size()));
      EXPECT_EQ(out, expected) << impl.name;
      // 往返：长度 0..200，并检查 2n 之后的字节没有被写。
      for (std::size_t n = 0; n <= 200; ++n) {
        const auto data = test::random_bytes(n, static_cast<std::uint32_t>(n + 7));
        ByteVec buf(2 * n + 16, 0xEE);
        impl.fn(data, buf);
        EXPECT_EQ(decode_hex_scalar(Bytes(buf).first(2 * n)), data) << impl.name << " n=" << n;
        EXPECT_TRUE(std::all_of(buf.begin() + 2 * n, buf.end(), [](auto x) { return x == 0xEE; }))
            << impl.name << " n=" << n;
      }
    }
  });
}

TEST(Ch14Exercise, Base64SkipWhitespace) {
  test::exercise([] {
    for (std::size_t n = 0; n <= 200; n += 7) {
      const auto data = test::random_bytes(n, static_cast<std::uint32_t>(n));
      const std::string s = base64_encode_ref(data);
      const auto coin = test::random_bytes(s.size(), 3);
      std::string spaced;
      for (std::size_t i = 0; i < s.size(); ++i) {
        spaced += s[i];
        if (coin[i] % 5 == 0) {
          spaced += " \t\r\n"[coin[i] / 5 % 4];
        }
        if (i % 76 == 75) {
          spaced += "\r\n";
        }
      }
      EXPECT_EQ(decode_base64_skip_whitespace(view(spaced)), data) << "n=" << n;
    }
    EXPECT_EQ(decode_base64_skip_whitespace(bytes(" \n\t\r ")), ByteVec{});
    EXPECT_EQ(decode_base64_skip_whitespace(bytes("QQ= =\n")), ByteVec({'A'}));
    EXPECT_EQ(decode_base64_skip_whitespace(bytes("Q R = =")), std::nullopt);
    EXPECT_EQ(decode_base64_skip_whitespace(bytes("Q Q=")), std::nullopt);
    EXPECT_EQ(decode_base64_skip_whitespace(bytes("QQ==\vQ")), std::nullopt);
  });
}
