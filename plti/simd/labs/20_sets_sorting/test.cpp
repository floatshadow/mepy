#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <bit>
#include <cstring>
#include <numeric>

using namespace simd;
using namespace simd::ch20;

namespace {
constexpr std::uint32_t sentinel = 0xA5A5A5A5;

// 从 [0, universe) 中取 n 个不同的值，升序返回。要求 n <= universe。
std::vector<std::uint32_t> random_set(std::size_t n, std::uint64_t universe, std::mt19937_64 &rng) {
  std::vector<std::uint32_t> v;
  while (v.size() < n) {
    while (v.size() < n) {
      v.push_back(static_cast<std::uint32_t>(rng() % universe));
    }
    std::sort(v.begin(), v.end());
    v.erase(std::unique(v.begin(), v.end()), v.end());
  }
  return v;
}

// 对每个实现检查 (a, b) 与 (b, a) 两种顺序：结果等于标量合并，输出容量恰好是
// min(|a|, |b|)，其后的哨兵不变。
void check_intersect(Set a, Set b, const char *what) {
  const std::size_t cap = std::min(a.size(), b.size());
  std::vector<std::uint32_t> expected(cap);
  expected.resize(intersect_merge(a, b, expected));
  for (const auto &impl : intersect_impls()) {
    for (const bool swapped : {false, true}) {
      std::vector<std::uint32_t> out(cap + 8, sentinel);
      const std::size_t k = swapped ? impl.fn(b, a, std::span(out.data(), cap))
                                    : impl.fn(a, b, std::span(out.data(), cap));
      ASSERT_EQ(k, expected.size()) << impl.name << " " << what << " swapped=" << swapped;
      EXPECT_TRUE(std::equal(expected.begin(), expected.end(), out.begin()))
          << impl.name << " " << what << " swapped=" << swapped;
      EXPECT_TRUE(std::all_of(out.begin() + static_cast<std::ptrdiff_t>(cap), out.end(),
                              [](auto x) { return x == sentinel; }))
          << impl.name << " " << what << " swapped=" << swapped;
    }
  }
}

std::vector<std::uint32_t> iota_step(std::size_t n, std::uint32_t first, std::uint32_t step) {
  std::vector<std::uint32_t> v(n);
  for (std::size_t i = 0; i < n; ++i) {
    v[i] = first + static_cast<std::uint32_t>(i) * step;
  }
  return v;
}
} // namespace

// 20.3 节 4+4 例子中 a 的 mask 是 0b1010，对应行把 lane 1 与 lane 3 的字节排到前面。
static_assert(compress4_table[0b1010] ==
              ByteRow{4, 5, 6, 7, 12, 13, 14, 15, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF});

// 在任何平台上用标量模拟 vqtbl1q_u8（索引 >= 16 输出 0），验证 16 行压缩表。
TEST(Ch20, Compress4TableModel) {
  const std::uint32_t lanes[4] = {0x03020100, 0x13121110, 0x23222120, 0x33323130};
  std::uint8_t bytes[16];
  std::memcpy(bytes, lanes, sizeof bytes);
  for (unsigned m = 0; m < 16; ++m) {
    std::uint8_t packed[16];
    for (unsigned q = 0; q < 16; ++q) {
      const std::uint8_t idx = compress4_table[m][q];
      packed[q] = idx < 16 ? bytes[idx] : 0;
    }
    std::uint32_t got[4];
    std::memcpy(got, packed, sizeof got);
    unsigned k = 0;
    for (unsigned l = 0; l < 4; ++l) {
      if ((m >> l) & 1) {
        EXPECT_EQ(got[k++], lanes[l]) << "m=" << m;
      }
    }
    for (; k < 4; ++k) {
      EXPECT_EQ(got[k], 0u) << "m=" << m;
    }
  }
}

// 20.3 节的例子：一次块比较输出 5 与 11，随后 a 推进。
TEST(Ch20, BlockExample) {
  const std::vector<std::uint32_t> a = {2, 5, 9, 11}, b = {3, 5, 11, 12};
  for (const auto &impl : intersect_impls()) {
    std::vector<std::uint32_t> out(4);
    out.resize(impl.fn(a, b, out));
    EXPECT_EQ(out, (std::vector<std::uint32_t>{5, 11})) << impl.name;
  }
}

// 20.2 节的 galloping 例子：25 在 b 中位于下标 6，24 与 41 不在 b 中。
TEST(Ch20, GallopingExample) {
  const std::vector<std::uint32_t> b = {1, 4, 6, 9, 13, 20, 25, 31, 40};
  for (const auto &impl : intersect_impls()) {
    for (const std::uint32_t x : {25u, 24u, 41u}) {
      const std::vector<std::uint32_t> a = {x};
      std::vector<std::uint32_t> out(1);
      out.resize(impl.fn(a, b, out));
      EXPECT_EQ(out, x == 25 ? a : std::vector<std::uint32_t>{}) << impl.name << " x=" << x;
    }
  }
}

TEST(Ch20, IntersectEdgeCases) {
  const std::vector<std::uint32_t> empty;
  const auto all = iota_step(1000, 0, 1);
  const auto evens = iota_step(500, 0, 2);
  const auto odds = iota_step(500, 1, 2);
  check_intersect(empty, empty, "empty/empty");
  check_intersect(empty, all, "empty/all");
  for (const std::size_t n : {1, 3, 4, 5, 8, 9, 1000}) {
    const Set prefix(all.data(), n);
    check_intersect(prefix, prefix, "equal"); // 全相等：每次块比较 mask 全 1，两方同时推进
  }
  check_intersect(evens, odds, "evens/odds"); // 交错：完全不相交，但值域交织
  check_intersect(all, evens, "all/evens");
  check_intersect(iota_step(300, 0, 1), iota_step(300, 300, 1), "disjoint ranges");
  // 20.4 节的反例：第二次块比较时 k = 3，完整的 4 元素 store 会写到 out[3..7)，而 out 只有 4 个元素。
  const std::vector<std::uint32_t> ov_a = {1, 2, 3, 10}, ov_b = {1, 2, 3, 4, 10, 11, 12, 13};
  check_intersect(ov_a, ov_b, "capacity counterexample");
  // 最高位为 1 的值：任何把 uint32 当作有符号数比较的写法都会在这里出错。
  const std::vector<std::uint32_t> hi_a = {0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFF0, 0xFFFFFFFE,
                                           0xFFFFFFFF};
  const std::vector<std::uint32_t> hi_b = {1, 2, 0x80000000, 0x80000001, 0xFFFFFFF0, 0xFFFFFFFF};
  check_intersect(hi_a, hi_b, "high bit");
}

// 短集合、小值域：交集稠密，块边界与标量尾部的各种组合都会出现。
TEST(Ch20, IntersectSmallRandom) {
  const std::size_t lengths[] = {0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 17, 33};
  std::mt19937_64 rng(20);
  for (const auto na : lengths) {
    for (const auto nb : lengths) {
      for (int rep = 0; rep < 4; ++rep) {
        const std::uint64_t universe = 2 * (na + nb) + 4;
        const auto a = random_set(na, universe, rng);
        const auto b = random_set(nb, universe, rng);
        check_intersect(a, b, "small random");
      }
    }
  }
}

// 长度比 1:1、1:16、1:1024。较小集合一半取自较大集合，一半随机，交集非空。
TEST(Ch20, IntersectRatios) {
  constexpr std::size_t large_n = 1 << 15;
  std::mt19937_64 rng(1024);
  const auto large = random_set(large_n, 4 * large_n, rng);
  for (const std::size_t ratio : {1, 16, 1024}) {
    const std::size_t m = large_n / ratio;
    std::vector<std::uint32_t> small = random_set(m - m / 2, 4 * large_n, rng);
    for (std::size_t t = 0; t < m / 2; ++t) {
      small.push_back(large[rng() % large_n]);
    }
    std::sort(small.begin(), small.end());
    small.erase(std::unique(small.begin(), small.end()), small.end());
    check_intersect(small, large, "ratio");
    // 两个独立的随机集合，交集约为 1/4。
    check_intersect(random_set(m, 4 * large_n, rng), large, "ratio independent");
  }
}

#if defined(__unix__) || defined(__APPLE__)
// a、b、out 都贴着保护页，out 恰好 min(|a|, |b|) 个元素：越过任一数组末尾的读写都会触发 SIGSEGV。
TEST(Ch20, IntersectGuardPage) {
  test::GuardedBuffer ga, gb, gout;
  auto place = [](test::GuardedBuffer &g, std::size_t n) {
    return reinterpret_cast<std::uint32_t *>(g.tail(n * sizeof(std::uint32_t)));
  };
  std::mt19937_64 rng(7);
  for (const std::size_t na : {0, 1, 3, 4, 5, 7, 8, 63, 64, 65, 500}) {
    for (const std::size_t nb : {0, 1, 4, 6, 8, 9, 64, 300, 1000}) {
      for (const std::uint64_t universe : {na + nb + 1, 4 * (na + nb) + 4}) {
        const auto a = random_set(na, universe, rng);
        const auto b = random_set(nb, universe, rng);
        std::copy(a.begin(), a.end(), place(ga, na));
        std::copy(b.begin(), b.end(), place(gb, nb));
        const Set sa(place(ga, na), na), sb(place(gb, nb), nb);
        const std::size_t cap = std::min(na, nb);
        std::vector<std::uint32_t> expected(cap);
        expected.resize(intersect_merge(a, b, expected));
        for (const auto &impl : intersect_impls()) {
          const std::span<std::uint32_t> out(place(gout, cap), cap);
          ASSERT_EQ(impl.fn(sa, sb, out), expected.size()) << impl.name << " " << na << "/" << nb;
          EXPECT_TRUE(std::equal(expected.begin(), expected.end(), out.begin())) << impl.name;
        }
      }
    }
  }
}
#endif

TEST(Ch20, BitsetAndCount) {
  std::mt19937_64 rng(64);
  const auto impls = bitset_and_count_impls();
  // 4 位的例子：0b1011 & 0b0110 = 0b0010，交集大小 1。
  const std::vector<std::uint64_t> x = {0b1011}, y = {0b0110};
  for (const auto &impl : impls) {
    EXPECT_EQ(impl.fn(x, y), 1u) << impl.name;
  }
  for (const std::size_t n : {0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 63, 64, 65, 1024, 4099}) {
    std::vector<std::uint64_t> a(n), b(n), ones(n, ~std::uint64_t{0});
    for (std::size_t i = 0; i < n; ++i) {
      a[i] = rng();
      b[i] = rng() & rng(); // 约 25% 置位
    }
    for (const auto &impl : impls) {
      EXPECT_EQ(impl.fn(a, b), bitset_and_count_scalar(a, b)) << impl.name << " n=" << n;
      // 全 1：每字节计数取最大值 8。n >= 64 时超过 31 块，NEON 的 uint8 累加器若不倒出就会回绕。
      EXPECT_EQ(impl.fn(ones, ones), 64 * n) << impl.name << " n=" << n;
    }
  }
}

TEST(Ch20, NetworkShape) {
  EXPECT_EQ(sort8_network.size(), 19u);
  for (const auto [lo, hi] : sort8_network) {
    EXPECT_LT(lo, hi);
    EXPECT_LT(hi, 8);
  }
}

// 20.7 节的逐层例子：每层结束后的中间结果。
TEST(Ch20, Sort8LayerExample) {
  const std::size_t layer_end[] = {4, 8, 10, 14, 16, 19};
  const std::array<std::array<std::uint32_t, 8>, 6> want = {{
      {1, 5, 3, 7, 0, 6, 2, 4},
      {1, 5, 3, 7, 0, 4, 2, 6},
      {1, 3, 5, 7, 0, 2, 4, 6},
      {0, 2, 4, 6, 1, 3, 5, 7},
      {0, 2, 1, 3, 4, 6, 5, 7},
      {0, 1, 2, 3, 4, 5, 6, 7},
  }};
  std::array<std::uint32_t, 8> v = {5, 1, 7, 3, 0, 6, 2, 4};
  std::size_t e = 0;
  for (std::size_t layer = 0; layer < 6; ++layer) {
    for (; e < layer_end[layer]; ++e) {
      const auto [lo, hi] = sort8_network[e];
      const std::uint32_t x = std::min(v[lo], v[hi]);
      v[hi] = std::max(v[lo], v[hi]);
      v[lo] = x;
    }
    EXPECT_EQ(v, want[layer]) << "layer " << layer + 1;
  }
}

// 穷举 8! = 40320 个排列。
TEST(Ch20, Sort8AllPermutations) {
  std::array<std::uint32_t, 8> perm;
  std::iota(perm.begin(), perm.end(), 0u);
  const auto sorted = perm;
  std::size_t count = 0;
  do {
    auto v = perm;
    sort8_scalar(v);
    ASSERT_EQ(v, sorted);
    ++count;
  } while (std::next_permutation(perm.begin(), perm.end()));
  EXPECT_EQ(count, 40320u);
}

// 0-1 原理：一个比较网络能排好全部 2^8 个 0/1 序列，就能排好任意输入。
// 这里同时检查重复值：每个 0/1 序列都有大量相等的元素。
TEST(Ch20, Sort8ZeroOneAndDuplicates) {
  for (unsigned m = 0; m < 256; ++m) {
    std::array<std::uint32_t, 8> v;
    for (unsigned r = 0; r < 8; ++r) {
      v[r] = (m >> r) & 1;
    }
    auto expected = v;
    std::sort(expected.begin(), expected.end());
    sort8_scalar(v);
    ASSERT_EQ(v, expected) << "m=" << m;
  }
  std::mt19937 rng(8);
  for (int t = 0; t < 1000; ++t) {
    std::array<std::uint32_t, 8> v;
    for (auto &x : v) {
      x = rng() % 3 == 0 ? 0xFFFFFFFFu - rng() % 3 : rng() % 3; // 重复值与最高位为 1 的值
    }
    auto expected = v;
    std::sort(expected.begin(), expected.end());
    sort8_scalar(v);
    ASSERT_EQ(v, expected);
  }
}

// 把全部 40320 个排列和 5 个 0/1 序列放进 40325 列，一次调用排好。
// 宽度不是 16 的倍数，尾部列也被覆盖。
TEST(Ch20, Sort8ColumnsAllPermutations) {
  std::vector<std::array<std::uint32_t, 8>> perms;
  std::array<std::uint32_t, 8> perm;
  std::iota(perm.begin(), perm.end(), 0u);
  do {
    perms.push_back(perm);
  } while (std::next_permutation(perm.begin(), perm.end()));
  const std::size_t width = perms.size() + 5; // 末尾 5 列是 0/1 序列
  for (const auto &impl : sort8_columns_impls()) {
    std::vector<std::uint32_t> rows(8 * width);
    for (std::size_t c = 0; c < width; ++c) {
      for (std::size_t r = 0; r < 8; ++r) {
        rows[r * width + c] =
            c < perms.size() ? perms[c][r] : static_cast<std::uint32_t>((c >> r) & 1);
      }
    }
    impl.fn(rows, width);
    for (std::size_t c = 0; c < width; ++c) {
      for (std::size_t r = 0; r < 8; ++r) {
        // 0/1 列排好后是 8 - ones 个 0 接 ones 个 1。
        const auto ones = static_cast<std::size_t>(std::popcount(c & 0xFFu));
        const std::uint32_t want =
            c < perms.size() ? static_cast<std::uint32_t>(r) : (r + ones >= 8 ? 1u : 0u);
        ASSERT_EQ(rows[r * width + c], want) << impl.name << " c=" << c << " r=" << r;
      }
    }
  }
}

// 任意宽度的随机矩阵与标量逐列一致。值含最高位为 1 的数，用有符号 min/max 会出错。
TEST(Ch20, Sort8ColumnsWidths) {
  std::mt19937 rng(16);
  for (const std::size_t width : {0, 1, 3, 4, 5, 15, 16, 17, 31, 32, 33, 100}) {
    std::vector<std::uint32_t> input(8 * width);
    for (auto &x : input) {
      x = rng() % 4 == 0 ? rng() % 4 : rng();
    }
    auto expected = input;
    sort8_columns_scalar(expected, width);
    for (const auto &impl : sort8_columns_impls()) {
      auto rows = input;
      impl.fn(rows, width);
      EXPECT_EQ(rows, expected) << impl.name << " width=" << width;
    }
  }
}

// key 重复时，只要求每列 key 有序，且每列的 (key, value) 多重集不变。
TEST(Ch20Exercise, Sort8Kv) {
  test::exercise([] {
    std::mt19937 rng(2);
    for (const std::size_t width : {0, 1, 3, 4, 5, 15, 16, 17, 33, 1000}) {
      for (const std::uint32_t key_range : {4u, 0u}) { // 0 表示取全部 uint32
        std::vector<std::uint32_t> keys(8 * width), values(8 * width);
        for (std::size_t i = 0; i < keys.size(); ++i) {
          keys[i] = key_range ? rng() % key_range : rng();
          values[i] = static_cast<std::uint32_t>(i); // 每个 value 唯一，能追踪它跟随了哪个 key
        }
        for (const auto &impl : sort8_kv_impls()) {
          auto k = keys, v = values;
          impl.fn(k, v, width);
          for (std::size_t c = 0; c < width; ++c) {
            std::vector<std::pair<std::uint32_t, std::uint32_t>> before, after;
            for (std::size_t r = 0; r < 8; ++r) {
              before.emplace_back(keys[r * width + c], values[r * width + c]);
              after.emplace_back(k[r * width + c], v[r * width + c]);
              if (r > 0) {
                ASSERT_LE(k[(r - 1) * width + c], k[r * width + c]) << impl.name << " c=" << c;
              }
            }
            std::sort(before.begin(), before.end());
            std::sort(after.begin(), after.end());
            ASSERT_EQ(before, after) << impl.name << " width=" << width << " c=" << c;
          }
        }
      }
    }
  });
}
