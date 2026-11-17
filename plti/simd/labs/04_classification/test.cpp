#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <random>
#include <string_view>

using namespace simd;
using namespace simd::ch04;

namespace {
// 标点及其行列邻居（同行或同列的非标点，例如 '+' '<' 'Z' '|'）各占一部分，其余是随机字节。
// 均匀随机字节中标点只占 6/256，几乎测不到相邻标点和行列交叉点。
std::vector<std::uint8_t> json_like_bytes(std::size_t n, std::uint32_t seed) {
  static constexpr char near[] = ",:[]{}+*-;<=Z\\z|\"0aA \n";
  std::mt19937 rng(seed);
  std::vector<std::uint8_t> v(n);
  for (auto &x : v) {
    const std::uint32_t r = rng();
    x = (r & 1) ? static_cast<std::uint8_t>(near[(r >> 1) % (sizeof(near) - 1)])
                : static_cast<std::uint8_t>(r >> 8);
  }
  return v;
}

std::uint64_t reference(bool (*in_set)(std::uint8_t), const std::uint8_t *p) {
  std::uint64_t m = 0;
  for (unsigned i = 0; i < 64; ++i) {
    m |= std::uint64_t{in_set(p[i])} << i;
  }
  return m;
}

bool is_whitespace(std::uint8_t x) { return x == ' ' || x == '\t' || x == '\n' || x == '\r'; }

// 对一组 64 字节块实现做三类检查：(i) 整块填同一个字节，覆盖全部 256 个值；
// (ii) 0..255 依次排成 4 块，每个值出现在不同的 lane；(iii) 随机块。
void check_block_impls(const std::vector<Impl<Block64Fn>> &impls, bool (*in_set)(std::uint8_t)) {
  std::array<std::uint8_t, 256> all{};
  for (unsigned x = 0; x < 256; ++x) {
    all[x] = static_cast<std::uint8_t>(x);
  }
  for (const auto &impl : impls) {
    for (unsigned c = 0; c < 256; ++c) {
      std::array<std::uint8_t, 64> block{};
      block.fill(static_cast<std::uint8_t>(c));
      const std::uint64_t expected = in_set(static_cast<std::uint8_t>(c)) ? ~std::uint64_t{0} : 0;
      EXPECT_EQ(impl.fn(block.data()), expected) << impl.name << " c=" << c;
    }
    for (unsigned k = 0; k < 4; ++k) {
      EXPECT_EQ(impl.fn(all.data() + 64 * k), reference(in_set, all.data() + 64 * k))
          << impl.name << " k=" << k;
    }
    for (std::uint32_t seed = 0; seed < 200; ++seed) {
      const auto block = json_like_bytes(64, seed);
      EXPECT_EQ(impl.fn(block.data()), reference(in_set, block.data()))
          << impl.name << " seed=" << seed;
    }
  }
}

bool structural(std::uint8_t x) { return is_structural_scalar(x); }
bool diagonal(std::uint8_t x) { return is_diagonal_scalar(x); }
} // namespace

// 4.2 节手推的数值：0x5B 两次查表得 4 与 4，0x2B 得 4 与 1。
TEST(Ch04, HandDerivedLookups) {
  const auto &t = structural_tables;
  EXPECT_EQ(t.lo[0xB], 4);
  EXPECT_EQ(t.hi[0x5], 4);
  EXPECT_TRUE(lookup(t, 0x5B));
  EXPECT_EQ(t.hi[0x2], 1);
  EXPECT_FALSE(lookup(t, 0x2B));
  // 只看行与列是否出现：行 {2,3,5,7} 与列 {A,B,C,D} 的乘积有 16 个点，其中 10 个不是标点。
  unsigned accepted = 0;
  for (unsigned x = 0; x < 256; ++x) {
    accepted += t.lo[x & 0x0F] != 0 && t.hi[x >> 4] != 0;
  }
  EXPECT_EQ(accepted, 16u);
}

// 4.3 节的 nibble_set 例子。
static_assert(nibble_set({5, 7}) == 0x00A0);
static_assert(nibble_set({0xB, 0xD}) == 0x2800);

// 4.4 节逐 lane 的表：`{"a":[1,` 前 8 个字节的 nibble、两次查表结果与 mask 位。
TEST(Ch04, LookupWalkthrough) {
  const auto &t = structural_tables;
  const std::string_view bytes8 = R"({"a":[1,)";
  constexpr std::array<std::uint8_t, 8> want_lo = {0xB, 0x2, 0x1, 0x2, 0xA, 0xB, 0x1, 0xC};
  constexpr std::array<std::uint8_t, 8> want_hi = {0x7, 0x2, 0x6, 0x2, 0x3, 0x5, 0x3, 0x2};
  constexpr std::array<std::uint8_t, 8> want_lo_tags = {4, 0, 0, 0, 2, 4, 0, 1};
  constexpr std::array<std::uint8_t, 8> want_hi_tags = {4, 1, 0, 1, 2, 4, 2, 1};
  std::uint64_t m = 0;
  for (unsigned i = 0; i < 8; ++i) {
    const auto x = static_cast<std::uint8_t>(bytes8[i]);
    const std::uint8_t lo = x & 0x0F;
    const std::uint8_t hi = x >> 4;
    EXPECT_EQ(lo, want_lo[i]) << i;
    EXPECT_EQ(hi, want_hi[i]) << i;
    EXPECT_EQ(t.lo[lo], want_lo_tags[i]) << i;
    EXPECT_EQ(t.hi[hi], want_hi_tags[i]) << i;
    m |= std::uint64_t{(t.lo[lo] & t.hi[hi]) != 0} << i;
  }
  EXPECT_EQ(m, 0xB1u);
  // 4.4 节的移位例子：16 位右移把 0x7D 的低 4 位移进 0x5B 所在字节，AND 0x0F 再清掉。
  constexpr std::uint16_t shifted = 0x7D5B >> 4;
  static_assert(shifted == 0x07D5);
  static_assert((shifted & 0xFF) == 0xD5 && ((shifted & 0xFF) & 0x0F) == 0x05);
}

// 两个矩形共用一个标签时，生成器得到行之并与列之并的乘积，多出交叉点。
TEST(Ch04, SharedTagAddsCrossPoints) {
  constexpr std::array<Rect, 2> merged{{
      {nibble_set({2}), nibble_set({0xC}), 0x01},
      {nibble_set({3}), nibble_set({0xA}), 0x01},
  }};
  constexpr NibbleTables t = make_tables(merged);
  EXPECT_TRUE(lookup(t, 0x2C));
  EXPECT_TRUE(lookup(t, 0x3A));
  EXPECT_TRUE(lookup(t, 0x2A)); // '*'
  EXPECT_TRUE(lookup(t, 0x3C)); // '<'
  EXPECT_FALSE(tables_match(t, structural));
}

// 4.4 节的例子：`{"a":[1,2]}` 后接 53 个空格，标点在位置 0、4、5、7、9、10。
TEST(Ch04, Structural64Example) {
  std::array<std::uint8_t, 64> block{};
  block.fill(' ');
  const std::string_view json = R"({"a":[1,2]})";
  std::copy(json.begin(), json.end(), block.begin());
  for (const auto &impl : structural64_impls()) {
    EXPECT_EQ(impl.fn(block.data()), 0x6B1u) << impl.name;
  }
  EXPECT_EQ(count_structural_scalar(bytes(json)), 6u);
}

TEST(Ch04, Structural64) { check_block_impls(structural64_impls(), structural); }

TEST(Ch04, Diagonal64) { check_block_impls(diagonal64_impls(), diagonal); }

TEST(Ch04, CountStructuralLengths) {
  for (const auto &impl : count_structural_impls()) {
    for (std::size_t n = 0; n <= 200; ++n) {
      const auto in = json_like_bytes(n, static_cast<std::uint32_t>(n));
      EXPECT_EQ(impl.fn(in), count_structural_scalar(in)) << impl.name << " n=" << n;
    }
    // 全是标点的长输入：每块的位图全 1。
    const std::vector<std::uint8_t> braces(1000, '{');
    EXPECT_EQ(impl.fn(braces), 1000u) << impl.name;
  }
}

#if defined(__unix__) || defined(__APPLE__)
// 输入贴着保护页：整块 load 若越过第 n 个字节就会触发 SIGSEGV。
TEST(Ch04, CountStructuralGuardPage) {
  test::GuardedBuffer buf;
  for (const auto &impl : count_structural_impls()) {
    for (std::size_t n = 0; n <= 200; ++n) {
      const auto data = json_like_bytes(n, static_cast<std::uint32_t>(n + 1000));
      std::uint8_t *p = buf.tail(n);
      std::copy(data.begin(), data.end(), p);
      EXPECT_EQ(impl.fn(Bytes(p, n)), count_structural_scalar(data)) << impl.name << " n=" << n;
    }
  }
}
#endif

TEST(Ch04Exercise, Whitespace64) {
  test::exercise([] { check_block_impls(whitespace64_impls(), is_whitespace); });
}
