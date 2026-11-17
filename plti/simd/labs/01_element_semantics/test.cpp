#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>

using namespace simd;
using namespace simd::ch01;

// 覆盖空输入、不足一块、整块边界前后，以及较长输入。
const std::size_t lengths[] = {0, 1, 15, 16, 17, 63, 64, 65, 127, 128, 129, 1000, 4099};

// 1.1 节的例子：reinterpret 只改变分组，拓宽按符号补零或复制符号位。
TEST(Ch01, ReinterpretAndWiden) {
  const std::array<std::uint8_t, 4> bytes{0x01, 0x02, 0x03, 0x04};
  const auto halves = std::bit_cast<std::array<std::uint16_t, 2>>(bytes); // 小端序
  EXPECT_EQ(halves[0], 0x0201u);
  EXPECT_EQ(halves[1], 0x0403u);
  const std::uint8_t ff = 0xFF;
  EXPECT_EQ(static_cast<std::uint16_t>(ff), 0x00FFu);
  EXPECT_EQ(static_cast<std::uint16_t>(static_cast<std::int16_t>(static_cast<std::int8_t>(ff))),
            0xFFFFu);
}

TEST(Ch01, LowerAsciiAllByteValues) {
  std::vector<std::uint8_t> in(256), out(256);
  for (unsigned x = 0; x < 256; ++x) {
    in[x] = static_cast<std::uint8_t>(x);
  }
  for (const auto &impl : lower_ascii_impls()) {
    impl.fn(in, out);
    for (unsigned x = 0; x < 256; ++x) {
      const bool upper = x >= 'A' && x <= 'Z';
      EXPECT_EQ(out[x], upper ? x + 32 : x) << impl.name << " x=" << x;
    }
  }
}

// 1.3 节的逐 lane 例子 "Ab@Z" 重复 16 次，共 64 字节，原生实现走主循环而非标量尾部。
TEST(Ch01, LowerAsciiWorkedExample) {
  std::vector<std::uint8_t> in, expected;
  for (int k = 0; k < 16; ++k) {
    in.insert(in.end(), {'A', 'b', '@', 'Z'});
    expected.insert(expected.end(), {'a', 'b', '@', 'z'});
  }
  for (const auto &impl : lower_ascii_impls()) {
    std::vector<std::uint8_t> out(in.size());
    impl.fn(in, out);
    EXPECT_EQ(out, expected) << impl.name;
  }
}

TEST(Ch01, LowerAsciiLengthsAndInPlace) {
  for (const auto &impl : lower_ascii_impls()) {
    for (const auto n : lengths) {
      const auto in = test::random_bytes(n);
      std::vector<std::uint8_t> expected(n), out(n), inplace = in;
      lower_ascii_scalar(in, expected);
      impl.fn(in, out);
      impl.fn(inplace, inplace);
      EXPECT_EQ(out, expected) << impl.name << " n=" << n;
      EXPECT_EQ(inplace, expected) << impl.name << " n=" << n;
    }
  }
}

TEST(Ch01, SumBytes) {
  for (const auto &impl : sum_bytes_impls()) {
    for (const auto n : lengths) {
      const auto in = test::random_bytes(n);
      EXPECT_EQ(impl.fn(in), sum_bytes_scalar(in)) << impl.name << " n=" << n;
    }
    // 1.4 节的 SAD 例子：字节 0..63 的 8 个分组和为 28, 92, ..., 476，总和 2016。
    std::vector<std::uint8_t> iota(64);
    for (std::size_t i = 0; i < iota.size(); ++i) {
      iota[i] = static_cast<std::uint8_t>(i);
    }
    EXPECT_EQ(impl.fn(iota), 2016u) << impl.name;
    // 全 0xFF 且长于 128 个 16 字节块：检查 NEON 的 uint16 累加器在溢出前被倒出。
    const std::vector<std::uint8_t> ones(70000, 0xFF);
    EXPECT_EQ(impl.fn(ones), 70000u * 255u) << impl.name;
  }
}

// FMA 只舍入一次。a = 1 + 2^-12 时 a*a = 1 + 2^-11 + 2^-24，
// 末项恰好是 float 在 [1,2) 中间距 2^-23 的一半，按偶数舍入后被丢弃。
TEST(Ch01, FmaRoundsOnce) {
  const float a = 1.0f + std::ldexp(1.0f, -12);
  const float c = -(1.0f + std::ldexp(1.0f, -11));
  const float product = a * a; // 单独一条语句，编译器不会把它与下面的加法收缩成 FMA
  EXPECT_EQ(product + c, 0.0f);
  EXPECT_EQ(std::fma(a, a, c), std::ldexp(1.0f, -24));
}

// float 在 [2^24, 2^25) 中间距为 2，每次单独加 1 都是平局，按偶数舍入后被丢弃。
TEST(Ch01, FloatAdditionOrder) {
  const float big = 16777216.0f; // 2^24
  const float one = 1.0f;
  EXPECT_EQ((big + one) + one, big);
  EXPECT_EQ(big + (one + one), 16777218.0f);
}

TEST(Ch01Exercise, NarrowSaturate) {
  test::exercise([] {
    const std::vector<std::uint16_t> in = {0, 1, 254, 255, 256, 300, 65535};
    const std::vector<std::uint8_t> expected = {0, 1, 254, 255, 255, 255, 255};
    for (const auto &impl : narrow_saturate_impls()) {
      std::vector<std::uint8_t> out(in.size());
      impl.fn(in, out);
      EXPECT_EQ(out, expected) << impl.name;
      // 长输入走完整块路径。
      std::vector<std::uint16_t> long_in(1000);
      for (std::size_t i = 0; i < long_in.size(); ++i) {
        long_in[i] = static_cast<std::uint16_t>(i * 7);
      }
      std::vector<std::uint8_t> long_out(long_in.size());
      impl.fn(long_in, long_out);
      for (std::size_t i = 0; i < long_in.size(); ++i) {
        EXPECT_EQ(long_out[i], std::min<unsigned>(long_in[i], 255)) << impl.name << " i=" << i;
      }
    }
  });
}

TEST(Ch01Exercise, SumSignedBytes) {
  test::exercise([] {
    const std::vector<std::uint8_t> in = {0x00, 0x7F, 0x80, 0xFF}; // 0 + 127 - 128 - 1
    EXPECT_EQ(sum_signed_bytes_scalar(in), -2);
    for (const auto n : lengths) {
      const auto data = test::random_bytes(n);
      EXPECT_EQ(sum_signed_bytes_native(data), sum_signed_bytes_scalar(data)) << "n=" << n;
    }
  });
}
