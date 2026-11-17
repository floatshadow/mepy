#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <numeric>

using namespace simd;
using namespace simd::ch18;

namespace {
using Values = std::vector<std::uint32_t>;
constexpr std::uint32_t sentinel = 0xDEADBEEF;

// 每种长度的最小与最大值：1 字节 0..255，2 字节 256..65535，依此类推。
std::uint32_t min_value(unsigned len) { return len == 1 ? 0 : 1u << (8 * (len - 1)); }
std::uint32_t max_value(unsigned len) { return len == 4 ? 0xFFFFFFFFu : (1u << (8 * len)) - 1; }

// 小值为主：7/8 的值落在 0..255，其余的长度多为 2..4 字节。uniform 的值几乎都是 4 字节。
enum class Dist { uniform, small };
Values make_values(std::size_t n, Dist dist, std::uint32_t seed) {
  std::mt19937 rng(seed);
  Values v(n);
  for (auto &x : v) {
    if (dist == Dist::uniform || rng() % 8 == 0) {
      x = static_cast<std::uint32_t>(rng()) >> (8 * (rng() % 3));
    } else {
      x = static_cast<std::uint32_t>(rng() % 256);
    }
  }
  return v;
}

std::size_t data_size(const Values &v) {
  return std::accumulate(v.begin(), v.end(), std::size_t{0},
                         [](std::size_t s, std::uint32_t x) { return s + byte_length(x); });
}

// 解码到比 count 多 4 个槽的缓冲，检查结果与 out[count..) 的哨兵。
void expect_decodes(const Impl<DecodeFn> &impl, EncodedView in, const Values &expected) {
  Values out(expected.size() + 4, sentinel);
  ASSERT_TRUE(impl.fn(in, out)) << impl.name << " n=" << expected.size();
  EXPECT_TRUE(std::equal(expected.begin(), expected.end(), out.begin()))
      << impl.name << " n=" << expected.size();
  EXPECT_TRUE(std::all_of(out.begin() + static_cast<std::ptrdiff_t>(expected.size()), out.end(),
                          [](std::uint32_t x) { return x == sentinel; }))
      << impl.name << " n=" << expected.size();
}
} // namespace

TEST(Ch18, ControlByteExample) {
  const Values v = {300, 7, 9, 0x01020304}; // 长度 [2,1,1,4]
  const Encoded e = encode(v);
  EXPECT_EQ(e.controls, (std::vector<std::uint8_t>{193}));
  EXPECT_EQ(e.data, (std::vector<std::uint8_t>{0x2C, 0x01, 7, 9, 0x04, 0x03, 0x02, 0x01}));
  EXPECT_EQ(decode4_scalar(193, e.data), (std::array<std::uint32_t, 4>{300, 7, 9, 0x01020304}));
  // 字段 j 在 bit 2j..2j+1：193 = 0b11'00'00'01，从值 0 到值 3 的长度是 2、1、1、4。
  EXPECT_EQ(field_length(193, 0), 2u);
  EXPECT_EQ(field_length(193, 1), 1u);
  EXPECT_EQ(field_length(193, 2), 1u);
  EXPECT_EQ(field_length(193, 3), 4u);
}

// 18.1 节的定宽 bit packing 例子：b = 3，值 i 占第 3i..3i+2 位。
TEST(Ch18, BitPackingExample) {
  const Values v = {5, 3, 7, 1};
  std::uint16_t packed = 0;
  for (unsigned i = 0; i < 4; ++i) {
    packed = static_cast<std::uint16_t>(packed | v[i] << (3 * i));
  }
  EXPECT_EQ(packed & 0xFF, 0xDD); // 字节 0：值 0、值 1、值 2 的低两位
  EXPECT_EQ(packed >> 8, 0x03);   // 字节 1：值 2 的最高位、值 3
  // 值 2 跨越字节边界：16 位小端数右移 6 位再取低 3 位。
  EXPECT_EQ((packed >> 6) & 0b111, 7);
}

// 在任何平台上用标量模拟 shuffle（索引 >= 16 输出 0，pshufb 与 TBL 对 0xFF 都如此），
// 检查 256 行表与长度表都和 decode4_scalar 一致。
TEST(Ch18, ShuffleTableModel) {
  for (unsigned c = 0; c < 256; ++c) {
    std::array<std::uint8_t, 16> src{};
    for (unsigned i = 0; i < 16; ++i) {
      src[i] = static_cast<std::uint8_t>(0xA0 + i);
    }
    std::array<std::uint32_t, 4> model{};
    for (unsigned i = 0; i < 16; ++i) {
      const std::uint8_t k = shuffle_table[c][i];
      const std::uint32_t byte = k < 16 ? src[k] : 0;
      model[i / 4] |= byte << (8 * (i % 4));
    }
    EXPECT_EQ(decode4_scalar(static_cast<std::uint8_t>(c), src), model) << "c=" << c;
    unsigned used = 0;
    for (const auto k : shuffle_table[c]) {
      used += k < 16;
    }
    EXPECT_EQ(length_table[c], used) << "c=" << c;
  }
}

// 256 个控制字节各一组，每个字段取该长度的最小或最大边界值。pattern 的 bit j
// 决定第 j 个字段取最大值，四种 pattern 是全最小、全最大与两种交替。
TEST(Ch18, AllControlsBoundaryValues) {
  for (const unsigned pattern : {0x0u, 0xFu, 0x5u, 0xAu}) {
    Values v;
    for (unsigned c = 0; c < 256; ++c) {
      for (unsigned j = 0; j < 4; ++j) {
        const unsigned len = field_length(c, j);
        v.push_back(((pattern >> j) & 1) ? max_value(len) : min_value(len));
      }
    }
    const Encoded e = encode(v);
    ASSERT_EQ(e.controls.size(), 256u);
    std::size_t offset = 0;
    for (unsigned c = 0; c < 256; ++c) {
      ASSERT_EQ(e.controls[c], c) << "pattern=" << pattern;
      const Bytes group = Bytes(e.data).subspan(offset, length_table[c]);
      const std::array<std::uint32_t, 4> expected{v[4 * c], v[4 * c + 1], v[4 * c + 2],
                                                  v[4 * c + 3]};
      EXPECT_EQ(decode4_scalar(static_cast<std::uint8_t>(c), group), expected) << "c=" << c;
      EXPECT_FALSE(decode4_scalar(static_cast<std::uint8_t>(c), group.first(group.size() - 1)))
          << "c=" << c;
      offset += length_table[c];
    }
    ASSERT_EQ(offset, e.data.size());
    // 补 16 个字节后每一组都满足整块读取的条件，原生实现对 256 个控制字节都走向量路径。
    std::vector<std::uint8_t> padded = e.data;
    padded.resize(padded.size() + 16, 0x5A);
    for (const auto &impl : decode_impls()) {
      expect_decodes(impl, e, v);
      expect_decodes(impl, EncodedView(e.count, e.controls, padded), v);
    }
  }
}

TEST(Ch18, RoundTrip) {
  std::vector<std::size_t> lengths(71);
  std::iota(lengths.begin(), lengths.end(), 0);
  lengths.push_back(100000);
  for (const auto dist : {Dist::uniform, Dist::small}) {
    for (const auto n : lengths) {
      const Values v = make_values(n, dist, static_cast<std::uint32_t>(n + 1));
      const Encoded e = encode(v);
      ASSERT_EQ(e.count, n);
      ASSERT_EQ(e.controls.size(), (n + 3) / 4);
      ASSERT_EQ(e.data.size(), data_size(v));
      for (const auto &impl : decode_impls()) {
        expect_decodes(impl, e, v);
      }
    }
  }
}

TEST(Ch18, PartialLastGroup) {
  const Values v = {1, 256, 65536}; // 长度 [1,2,3]，第四个字段写 0
  Encoded e = encode(v);
  EXPECT_EQ(e.controls, (std::vector<std::uint8_t>{0 + 1 * 4 + 2 * 16}));
  EXPECT_EQ(e.data, (std::vector<std::uint8_t>{1, 0x00, 0x01, 0x00, 0x00, 0x01}));
  for (const auto &impl : decode_impls()) {
    expect_decodes(impl, e, v);
  }
  // 有效个数由 count 决定，解码器不看末组多余字段。
  e.controls[0] |= 0xC0;
  for (const auto &impl : decode_impls()) {
    expect_decodes(impl, e, v);
  }
}

TEST(Ch18, TruncatedInput) {
  for (const auto dist : {Dist::uniform, Dist::small}) {
    for (std::size_t n = 1; n <= 70; ++n) {
      const Values v = make_values(n, dist, static_cast<std::uint32_t>(n + 3));
      const Encoded e = encode(v);
      const Bytes data(e.data);
      const Bytes controls(e.controls);
      Values out(n);
      for (const auto &impl : decode_impls()) {
        EXPECT_FALSE(impl.fn(EncodedView(n, controls, data.first(data.size() - 1)), out))
            << impl.name << " n=" << n;
        EXPECT_FALSE(impl.fn(EncodedView(n, controls.first(controls.size() - 1), data), out))
            << impl.name << " n=" << n;
      }
    }
  }
}

TEST(Ch18, OutputCapacity) {
  for (const std::size_t n : {1, 4, 5, 64, 1000}) {
    const Values v = make_values(n, Dist::small, static_cast<std::uint32_t>(n));
    const Encoded e = encode(v);
    for (const auto &impl : decode_impls()) {
      Values small(n - 1), exact(n);
      EXPECT_FALSE(impl.fn(e, small)) << impl.name << " n=" << n;
      EXPECT_TRUE(impl.fn(e, exact)) << impl.name << " n=" << n;
      EXPECT_EQ(exact, v) << impl.name << " n=" << n;
    }
  }
}

// controls、data、out 都贴着保护页。原生实现在剩余数据不足 16 字节时必须换到标量路径，
// 否则最后几组的 16 字节读会越过 data 的末尾。截断的输入也不能越界读。
TEST(Ch18, GuardPage) {
  test::GuardedBuffer gctl, gdata, gout;
  std::vector<std::size_t> lengths(65);
  std::iota(lengths.begin(), lengths.end(), 0);
  lengths.push_back(1000);
  for (const auto dist : {Dist::uniform, Dist::small}) {
    for (const auto n : lengths) {
      const Values v = make_values(n, dist, static_cast<std::uint32_t>(n + 5));
      const Encoded e = encode(v);
      const std::size_t nc = e.controls.size(), nd = e.data.size();
      std::copy(e.controls.begin(), e.controls.end(), gctl.tail(nc));
      std::copy(e.data.begin(), e.data.end(), gdata.tail(nd));
      const std::span<std::uint32_t> out(reinterpret_cast<std::uint32_t *>(gout.tail(4 * n)), n);
      for (const auto &impl : decode_impls()) {
        ASSERT_TRUE(impl.fn(EncodedView(n, Bytes(gctl.tail(nc), nc), Bytes(gdata.tail(nd), nd)),
                            out))
            << impl.name << " n=" << n;
        EXPECT_TRUE(std::equal(v.begin(), v.end(), out.begin())) << impl.name << " n=" << n;
        if (n > 0) {
          std::copy(e.data.begin(), e.data.end() - 1, gdata.tail(nd - 1));
          EXPECT_FALSE(impl.fn(
              EncodedView(n, Bytes(gctl.tail(nc), nc), Bytes(gdata.tail(nd - 1), nd - 1)), out))
              << impl.name << " n=" << n;
          std::copy(e.data.begin(), e.data.end(), gdata.tail(nd));
        }
      }
    }
  }
}

TEST(Ch18Exercise, DecodeDelta) {
  test::exercise([] {
    // 递增序列：间隔多为 0..15，偶尔很大。
    std::mt19937 rng(7);
    Values seq(1000);
    std::uint32_t x = 1000;
    for (auto &s : seq) {
      x += rng() % 16 == 0 ? static_cast<std::uint32_t>(rng() % 100000) : rng() % 16;
      s = x;
    }
    // 按 chunk 编码各自的差值，carry 在 chunk 之间传递。chunk 长度含 0 与不足一组的值。
    const std::size_t sizes[] = {0, 1, 3, 4, 5, 7, 64, 100, 816};
    std::uint32_t carry = 0;
    std::size_t start = 0;
    for (const auto k : sizes) {
      Values deltas(k);
      for (std::size_t i = 0; i < k; ++i) {
        deltas[i] = seq[start + i] - (start + i == 0 ? 0 : seq[start + i - 1]);
      }
      const Encoded e = encode(deltas);
      Values out(k);
      const auto last = decode_delta(e, out, carry);
      ASSERT_TRUE(last.has_value()) << "start=" << start;
      const auto first = seq.begin() + static_cast<std::ptrdiff_t>(start);
      EXPECT_TRUE(std::equal(out.begin(), out.end(), first)) << "start=" << start;
      carry = *last;
      start += k;
    }
    ASSERT_EQ(start, seq.size());
    EXPECT_EQ(carry, seq.back());
    // 回绕：0xFFFFFFF0 + 0x20 = 0x10（模 2^32）。
    const Values wrap = {0x20};
    Values one(1);
    EXPECT_EQ(decode_delta(encode(wrap), one, 0xFFFFFFF0u), 0x10u);
    // 失败条件与 decode_* 相同。
    Encoded e = encode(seq);
    Values small(seq.size() - 1);
    EXPECT_FALSE(decode_delta(e, small, 0).has_value());
    e.data.pop_back();
    Values out(seq.size());
    EXPECT_FALSE(decode_delta(e, out, 0).has_value());
  });
}

TEST(Ch18Exercise, Leb128) {
  test::exercise([] {
    // 7 位一组的长度边界：2^7、2^14、2^21、2^28 两侧。
    const Values edges = {0, 127, 128, 16383, 16384, (1u << 21) - 1, 1u << 21, (1u << 28) - 1,
                          1u << 28, 0xFFFFFFFFu};
    const auto enc = leb128_encode(edges);
    EXPECT_EQ(enc.size(), 1u + 1 + 2 + 2 + 3 + 3 + 4 + 4 + 5 + 5);
    EXPECT_EQ(leb128_encode(Values{300}), (std::vector<std::uint8_t>{0xAC, 0x02}));
    Values out(edges.size());
    EXPECT_EQ(leb128_decode(enc, out), enc.size());
    EXPECT_EQ(out, edges);
    // 截断：少最后一个字节，最后一个值的 continuation 位指向不存在的字节。
    EXPECT_FALSE(leb128_decode(Bytes(enc).first(enc.size() - 1), out).has_value());
    // 第 5 字节超过 0x0F（值超出 32 位），或第 5 字节仍带 continuation 位。
    Values one(1);
    const std::vector<std::uint8_t> too_big = {0x80, 0x80, 0x80, 0x80, 0x10};
    const std::vector<std::uint8_t> too_long = {0x80, 0x80, 0x80, 0x80, 0x80, 0x00};
    EXPECT_FALSE(leb128_decode(too_big, one).has_value());
    EXPECT_FALSE(leb128_decode(too_long, one).has_value());
    for (const auto dist : {Dist::uniform, Dist::small}) {
      const Values v = make_values(1000, dist, 9);
      const auto bytes = leb128_encode(v);
      Values back(v.size());
      EXPECT_EQ(leb128_decode(bytes, back), bytes.size());
      EXPECT_EQ(back, v);
    }
  });
}
