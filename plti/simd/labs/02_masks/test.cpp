#include "kernels.hpp"
#include "simd/testing.hpp"
#if defined(__aarch64__)
#include "neon_mask.hpp"
#endif
#include <array>
#include <bit>
#include <random>

using namespace simd;
using namespace simd::ch02;

namespace {
bool contains(Bytes set, std::uint8_t x) {
  for (const std::uint8_t c : set) {
    if (c == x) {
      return true;
    }
  }
  return false;
}

// 按定义逐字节计算全部命中位置。标量参考实现也与它对照。
std::vector<std::size_t> naive_positions(Bytes input, Bytes needles) {
  std::vector<std::size_t> out;
  for (std::size_t i = 0; i < input.size(); ++i) {
    if (contains(needles, input[i])) {
      out.push_back(i);
    }
  }
  return out;
}

// 不含任何 needle 的随机背景：命中只出现在测试显式写入的位置。
void fill_background(std::uint8_t *p, std::size_t n, Bytes needles, std::uint32_t seed) {
  std::mt19937 rng(seed);
  for (std::size_t i = 0; i < n; ++i) {
    auto x = static_cast<std::uint8_t>(rng());
    while (contains(needles, x)) {
      ++x;
    }
    p[i] = x;
  }
}

std::vector<std::uint8_t> background(std::size_t n, Bytes needles, std::uint32_t seed = 0x51ad) {
  std::vector<std::uint8_t> v(n);
  fill_background(v.data(), n, needles, seed);
  return v;
}

// 16 个 lane 的布尔向量（bit i 对应 lane i）在 nibble_mask 格式下的期望值。
std::uint64_t spread_nibbles(std::uint32_t b) {
  std::uint64_t m = 0;
  for (unsigned i = 0; i < 16; ++i) {
    if ((b >> i) & 1) {
      m |= std::uint64_t{0xF} << (4 * i);
    }
  }
  return m;
}

// 1 到 4 个 needle 的代表集合，包含高位字节 0xFF 与 0x80。
const std::vector<std::vector<std::uint8_t>> needle_sets = {
    {','}, {',', 0xFF}, {',', ';', 0x80}, {',', ';', '\n', '"'}};
} // namespace

TEST(Ch02, EmitPositions) {
  std::vector<std::uint64_t> masks = {0, 1, 0x28, std::uint64_t{1} << 63, ~std::uint64_t{0},
                                      0x8000000000000001};
  std::mt19937_64 rng(0x51ad);
  for (int t = 0; t < 1000; ++t) {
    // 两个随机数相与，置位密度约为 1/4，与单个随机数的 1/2 互补。
    const std::uint64_t r = rng();
    masks.push_back(t % 2 ? r : r & rng());
  }
  for (const std::uint64_t m : masks) {
    std::vector<std::size_t> expected;
    for (std::size_t i = 0; i < 64; ++i) {
      if ((m >> i) & 1) {
        expected.push_back(1000 + i);
      }
    }
    // 多留一项哨兵，检查 emit_positions 不多写。
    std::vector<std::size_t> out(65, 12345);
    const std::size_t k = emit_positions(m, 1000, out.data());
    ASSERT_EQ(k, static_cast<std::size_t>(std::popcount(m))) << std::hex << m;
    EXPECT_EQ(std::vector<std::size_t>(out.begin(), out.begin() + k), expected) << std::hex << m;
    EXPECT_EQ(out[k], 12345u) << std::hex << m;
  }
  // 0x28 = 0b101000：正文中的手算例子。
  std::size_t out[2];
  ASSERT_EQ(emit_positions(0x28, 0, out), 2u);
  EXPECT_EQ(out[0], 3u);
  EXPECT_EQ(out[1], 5u);
}

#if defined(__aarch64__)
// 16 个 lane 的布尔向量只有 2^16 种，可以全部检查。
TEST(Ch02, NeonMasksExhaustive) {
  for (std::uint32_t b = 0; b < (1u << 16); ++b) {
    std::array<std::uint8_t, 16> lanes{};
    for (unsigned i = 0; i < 16; ++i) {
      lanes[i] = ((b >> i) & 1) ? 0xFF : 0x00;
    }
    const uint8x16_t eq = vld1q_u8(lanes.data());
    ASSERT_EQ(movemask16(eq), b);
    const std::uint64_t m = nibble_mask(eq);
    ASSERT_EQ(m, spread_nibbles(b)) << "b=" << b;
    // 全零时 countr_zero 为 64，除以 4 得 16，恰好等于"本块没有命中"的 lane 数。
    ASSERT_EQ(std::countr_zero(m) / 4, std::countr_zero(static_cast<std::uint16_t>(b)));
  }
}

TEST(Ch02, NeonMovemask64) {
  std::vector<std::uint64_t> masks = {0, ~std::uint64_t{0}};
  for (unsigned i = 0; i < 64; ++i) {
    masks.push_back(std::uint64_t{1} << i);
    masks.push_back(~(std::uint64_t{1} << i));
  }
  std::mt19937_64 rng(0x51ad);
  for (int t = 0; t < 1000; ++t) {
    masks.push_back(rng());
  }
  for (const std::uint64_t m : masks) {
    std::array<std::uint8_t, 64> lanes{};
    for (unsigned i = 0; i < 64; ++i) {
      lanes[i] = ((m >> i) & 1) ? 0xFF : 0x00;
    }
    const std::uint64_t got = movemask64(vld1q_u8(lanes.data()), vld1q_u8(lanes.data() + 16),
                                         vld1q_u8(lanes.data() + 32), vld1q_u8(lanes.data() + 48));
    ASSERT_EQ(got, m) << std::hex << m;
  }
}
#endif

// 2.4 节的手算例子：64 字节输入以 "ab;c," 开头，needle 为 {',', ';'}。
// 合并后的 mask 低位是 0b10100，首个命中是位置 2。去掉 ';' 后首个命中是位置 4。
TEST(Ch02, FindFirstOfTextExample) {
  std::vector<std::uint8_t> input(64, 'x');
  const char prefix[] = "ab;c,";
  std::copy(prefix, prefix + 5, input.begin());
  const std::array<std::uint8_t, 2> needles = {',', ';'};
  for (const auto &impl : find_first_of_impls()) {
    EXPECT_EQ(impl.fn(input, needles), 2u) << impl.name;
    auto v = input;
    v[2] = 'x';
    EXPECT_EQ(impl.fn(v, needles), 4u) << impl.name;
  }
}

// 每个字节值都作为 needle 出现一次。输入是 0..255 的正序或逆序，长 512 字节，
// 所以每个值的首个位置已知，并分布在 4 个 64 字节块中。
TEST(Ch02, FindFirstOfAllByteValues) {
  std::vector<std::uint8_t> up(512), down(512);
  for (std::size_t i = 0; i < 512; ++i) {
    up[i] = static_cast<std::uint8_t>(i);
    down[i] = static_cast<std::uint8_t>(255 - i);
  }
  for (const auto &impl : find_first_of_impls()) {
    for (unsigned v = 0; v < 256; ++v) {
      const std::array<std::uint8_t, 1> one = {static_cast<std::uint8_t>(v)};
      EXPECT_EQ(impl.fn(up, one), v) << impl.name << " v=" << v;
      EXPECT_EQ(impl.fn(down, one), 255 - v) << impl.name << " v=" << v;
      // 两个 needle 时返回两者中较早的位置。
      const std::array<std::uint8_t, 2> two = {static_cast<std::uint8_t>(v),
                                               static_cast<std::uint8_t>(v / 2)};
      EXPECT_EQ(impl.fn(up, two), v / 2) << impl.name << " v=" << v;
    }
  }
}

// 长度 0..129 覆盖空输入、不足一块和两个整块前后。每个位置单独放一个命中，
// 并在末尾再放一个，检查返回的是首个而不是任意一个。
TEST(Ch02, FindFirstOfLengthsAndPositions) {
  for (const auto &impl : find_first_of_impls()) {
    for (const auto &needles : needle_sets) {
      for (std::size_t n = 0; n <= 129; ++n) {
        auto input = background(n, needles, static_cast<std::uint32_t>(n));
        ASSERT_EQ(impl.fn(input, needles), n) << impl.name << " n=" << n;
        for (std::size_t p = 0; p < n; ++p) {
          auto v = input;
          v[p] = needles[p % needles.size()];
          v[n - 1] = needles.back();
          ASSERT_EQ(impl.fn(v, needles), p) << impl.name << " n=" << n << " p=" << p;
        }
      }
    }
  }
}

// 较长输入：命中位于 16 字节块（NEON）、64 字节块（AVX-512）与 256 字节组（avx512_probe）
// 的边界前后，以及最后一个字节。
TEST(Ch02, FindFirstOfBlockBoundaries) {
  const std::vector<std::uint8_t> needles = {',', ';', '\n', '"'};
  for (const std::size_t n : {1000u, 4099u}) {
    const auto input = background(n, needles);
    const std::size_t positions[] = {0,   15,  16,  17,  63,  64,  65,  127, 128,
                                     191, 255, 256, 257, 511, 512, 513, n - 1};
    for (const auto &impl : find_first_of_impls()) {
      EXPECT_EQ(impl.fn(input, needles), n) << impl.name << " n=" << n;
      for (const std::size_t p : positions) {
        auto v = input;
        v[p] = needles[p % 4];
        if (p + 1 < n) {
          v[p + 1] = needles[0]; // 紧邻的第二个命中不能遮住第一个
        }
        EXPECT_EQ(impl.fn(v, needles), p) << impl.name << " n=" << n << " p=" << p;
      }
    }
  }
  // 随机输入与随机 needle 集合：命中密度约为 k/256，与标量参考对照。
  std::mt19937 rng(0x51ad);
  for (int t = 0; t < 200; ++t) {
    const auto input = test::random_bytes(1000 + static_cast<std::size_t>(t), rng());
    std::vector<std::uint8_t> needles(1 + t % 4);
    for (auto &c : needles) {
      c = static_cast<std::uint8_t>(rng());
    }
    const auto expected = naive_positions(input, needles);
    const std::size_t first = expected.empty() ? input.size() : expected[0];
    for (const auto &impl : find_first_of_impls()) {
      EXPECT_EQ(impl.fn(input, needles), first) << impl.name << " t=" << t;
    }
  }
}

TEST(Ch02, FindFirstOfEmptyAndRepeatedNeedles) {
  const auto input = test::random_bytes(300);
  const std::uint8_t x = input[200];
  const std::array<std::uint8_t, 4> repeated = {x, x, x, x};
  const auto expected = naive_positions(input, repeated);
  for (const auto &impl : find_first_of_impls()) {
    for (const std::size_t n : {0u, 1u, 64u, 300u}) {
      EXPECT_EQ(impl.fn(Bytes(input).first(n), {}), n) << impl.name << " n=" << n;
    }
    EXPECT_EQ(impl.fn(input, repeated), expected[0]) << impl.name;
  }
}

#if defined(__unix__) || defined(__APPLE__)
// 输入末尾紧贴不可访问页。整块 load 若越过 input.size()，进程收到 SIGSEGV。
// 255..321 覆盖 avx512_probe 的 256 字节组路径。
TEST(Ch02, FindFirstOfGuardPage) {
  test::GuardedBuffer guard;
  const std::vector<std::uint8_t> needles = {',', ';', '\n', '"'};
  std::vector<std::size_t> lengths;
  for (std::size_t n = 0; n <= 129; ++n) {
    lengths.push_back(n);
  }
  for (const std::size_t n : {255u, 256u, 257u, 319u, 320u, 321u}) {
    lengths.push_back(n);
  }
  for (const auto &impl : find_first_of_impls()) {
    for (const std::size_t n : lengths) {
      std::uint8_t *p = guard.tail(n);
      fill_background(p, n, needles, static_cast<std::uint32_t>(n));
      // n=0 时 p 指向不可访问页，空输入一个字节也不能读。
      EXPECT_EQ(impl.fn(Bytes(p, n), needles), n) << impl.name << " n=" << n;
      if (n > 0) {
        p[n - 1] = '"';
        EXPECT_EQ(impl.fn(Bytes(p, n), needles), n - 1) << impl.name << " n=" << n;
      }
    }
  }
}
#endif

TEST(Ch02Exercise, PositionsOf) {
  test::exercise([] {
    // nibble_mask 的输出只有 2^16 种合法值，这里全部检查。
    for (std::uint32_t b = 0; b < (1u << 16); ++b) {
      std::array<std::size_t, 17> out;
      out.fill(12345);
      const std::size_t k = positions_of(spread_nibbles(b), 100, out.data());
      ASSERT_EQ(k, static_cast<std::size_t>(std::popcount(b))) << "b=" << b;
      std::size_t j = 0;
      for (unsigned i = 0; i < 16; ++i) {
        if ((b >> i) & 1) {
          ASSERT_EQ(out[j++], 100 + i) << "b=" << b;
        }
      }
      ASSERT_EQ(out[k], 12345u) << "b=" << b;
    }
  });
}

TEST(Ch02Exercise, FindAllOf) {
  test::exercise([] {
    std::vector<std::size_t> lengths;
    for (std::size_t n = 0; n <= 129; ++n) {
      lengths.push_back(n);
    }
    lengths.push_back(1000);
    lengths.push_back(4099);
    for (const auto &impl : find_all_of_impls()) {
      for (const auto &needles : needle_sets) {
        for (const std::size_t n : lengths) {
          // 稀疏：约 k/256 的字节命中。密集：输入只由 needle 与一个其他字节组成。
          const auto sparse = test::random_bytes(n, static_cast<std::uint32_t>(n));
          auto dense = sparse;
          for (auto &x : dense) {
            x = (x & 1) ? needles[x % needles.size()] : 'a';
          }
          EXPECT_EQ(impl.fn(sparse, needles), naive_positions(sparse, needles))
              << impl.name << " n=" << n;
          EXPECT_EQ(impl.fn(dense, needles), naive_positions(dense, needles))
              << impl.name << " n=" << n;
        }
      }
      // 全部字节都命中：每个位置恰好报告一次。
      const std::vector<std::uint8_t> all(200, ',');
      EXPECT_EQ(impl.fn(all, needle_sets[0]).size(), 200u) << impl.name;
#if defined(__unix__) || defined(__APPLE__)
      test::GuardedBuffer guard;
      for (std::size_t n = 0; n <= 129; ++n) {
        std::uint8_t *p = guard.tail(n);
        for (std::size_t i = 0; i < n; ++i) {
          p[i] = (i % 3 == 0) ? ',' : 'a';
        }
        const Bytes in(p, n);
        EXPECT_EQ(impl.fn(in, needle_sets[0]), naive_positions(in, needle_sets[0]))
            << impl.name << " n=" << n;
      }
#endif
    }
  });
}

TEST(Ch02Exercise, CountOf) {
  test::exercise([] {
    for (const auto &needles : needle_sets) {
      for (const std::size_t n : {0u, 1u, 15u, 16u, 17u, 63u, 64u, 65u, 129u, 1000u, 70000u}) {
        auto input = test::random_bytes(n, static_cast<std::uint32_t>(n));
        const std::size_t expected = naive_positions(input, needles).size();
        EXPECT_EQ(count_of_scalar(input, needles), expected) << "n=" << n;
        EXPECT_EQ(count_of_native(input, needles), expected) << "n=" << n;
        // 全部命中：检查按字节计数的累加器不会回绕。
        std::fill(input.begin(), input.end(), needles[0]);
        EXPECT_EQ(count_of_native(input, needles), n) << "n=" << n;
      }
    }
  });
}
