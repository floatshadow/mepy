#include "kernels.hpp"
#include "simd/testing.hpp"
#include <cstring>
#include <new>

using namespace simd;
using namespace simd::ch07;

namespace {
// 覆盖空输入、NEON 块（4）、AVX-512 AoS 块（8）、SoA 块（16）边界前后，以及较长输入。
const std::size_t lengths[] = {0, 1, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 1000, 4099};

// tag 取自 0..tag_range-1，value 取自 0..value_range-1。取值域很小时 value 经常等于 tag，
// 可以检查 AoS 实现没有把奇数 lane（value）当作 tag，或把偶数 lane（tag）当作 value。
std::vector<Record> random_rows(std::size_t n, std::uint32_t tag_range, std::uint32_t value_range,
                                std::uint32_t seed = 0x51ad) {
  std::mt19937 rng(seed);
  std::vector<Record> rows(n);
  for (auto &r : rows) {
    r.tag = static_cast<std::uint32_t>(rng() % tag_range);
    r.value = static_cast<std::uint32_t>(rng() % value_range);
  }
  return rows;
}

std::vector<std::uint32_t> run(SelectAosFn *fn, std::span<const Record> rows, std::uint32_t t,
                               std::uint32_t threshold) {
  return select_to_vector(fn, rows, rows.size(), t, threshold);
}
} // namespace

TEST(Ch07, SmallExample) {
  const std::vector<Record> rows = {{1, 5}, {2, 9}, {1, 10}};
  for (const auto &impl : select_aos_impls()) {
    EXPECT_EQ(run(impl.fn, rows, 1, 6), (std::vector<std::uint32_t>{2})) << impl.name;
  }
  // 10 条记录：命中第 0、3、8、9 行。第 8、9 行落在 AVX-512 AoS 的标量尾部。
  // 第 2、6 行的 value 等于 t，第 2 行的 tag 等于 threshold，用来检查奇偶 lane 没有混用。
  const std::vector<Record> ten = {{7, 3}, {7, 2}, {3, 7}, {7, 9}, {0, 7},
                                   {7, 0}, {2, 7}, {7, 1}, {7, 7}, {7, 8}};
  const auto cols = to_soa(ten);
  for (const auto &impl : select_aos_impls()) {
    EXPECT_EQ(run(impl.fn, ten, 7, 3), (std::vector<std::uint32_t>{0, 3, 8, 9})) << impl.name;
  }
  for (const auto &impl : select_soa_impls()) {
    EXPECT_EQ(select_to_vector(impl.fn, cols, ten.size(), 7, 3),
              (std::vector<std::uint32_t>{0, 3, 8, 9}))
        << impl.name;
  }
}

TEST(Ch07, ToSoa) {
  const auto rows = random_rows(37, 1000, 1000);
  const auto cols = to_soa(rows);
  ASSERT_EQ(cols.tags.size(), rows.size());
  ASSERT_EQ(cols.values.size(), rows.size());
  for (std::size_t i = 0; i < rows.size(); ++i) {
    EXPECT_EQ(cols.tags[i], rows[i].tag);
    EXPECT_EQ(cols.values[i], rows[i].value);
  }
}

TEST(Ch07, SelectMatchesScalar) {
  struct Case {
    std::uint32_t tag_range, value_range, t, threshold;
  };
  // 依次是：小取值域（value 常等于 tag）、低选择率、约一半命中、全命中、无命中。
  const Case cases[] = {{3, 3, 1, 1}, {10, 100, 0, 90}, {2, 100, 1, 1}, {1, 1, 0, 0}, {4, 4, 9, 0}};
  for (const auto n : lengths) {
    for (const auto &c : cases) {
      const auto rows = random_rows(n, c.tag_range, c.value_range);
      const auto expected = run(select_aos_scalar, rows, c.t, c.threshold);
      const auto cols = to_soa(rows);
      for (const auto &impl : select_aos_impls()) {
        EXPECT_EQ(run(impl.fn, rows, c.t, c.threshold), expected) << impl.name << " n=" << n;
      }
      for (const auto &impl : select_soa_impls()) {
        EXPECT_EQ(select_to_vector(impl.fn, cols, n, c.t, c.threshold), expected)
            << impl.name << " n=" << n;
      }
    }
  }
}

// value 比较必须无符号：0x80000000 与 0xFFFFFFFF 在有符号比较下是负数。
TEST(Ch07, UnsignedThreshold) {
  std::vector<Record> rows(40);
  const std::uint32_t values[] = {0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFE, 0xFFFFFFFF};
  for (std::size_t i = 0; i < rows.size(); ++i) {
    rows[i] = {static_cast<std::uint32_t>(i % 2), values[i % 6]};
  }
  const auto cols = to_soa(rows);
  for (const std::uint32_t threshold : {0u, 1u, 0x80000000u, 0xFFFFFFFFu}) {
    std::vector<std::uint32_t> expected;
    for (std::size_t i = 0; i < rows.size(); ++i) {
      if (rows[i].tag == 0 && rows[i].value >= threshold) {
        expected.push_back(static_cast<std::uint32_t>(i));
      }
    }
    for (const auto &impl : select_aos_impls()) {
      EXPECT_EQ(run(impl.fn, rows, 0, threshold), expected) << impl.name << " th=" << threshold;
    }
    for (const auto &impl : select_soa_impls()) {
      EXPECT_EQ(select_to_vector(impl.fn, cols, rows.size(), 0, threshold), expected)
          << impl.name << " th=" << threshold;
    }
  }
}

#if defined(__unix__) || defined(__APPLE__)
// 输入记录贴着保护页末尾，输出缓冲恰好 n 个元素也贴着另一页末尾。
TEST(Ch07, GuardPage) {
  test::GuardedBuffer in_buf, out_buf;
  for (std::size_t n = 0; n <= 40; ++n) {
    const auto rows = random_rows(n, 2, 2, static_cast<std::uint32_t>(n));
    auto *p = new (in_buf.tail(n * sizeof(Record))) Record[n];
    if (n != 0) {
      std::memcpy(p, rows.data(), n * sizeof(Record));
    }
    const std::span<const Record> guarded(p, n);
    auto *o = reinterpret_cast<std::uint32_t *>(out_buf.tail(n * sizeof(std::uint32_t)));
    const auto expected = run(select_aos_scalar, rows, 1, 1);
    for (const auto &impl : select_aos_impls()) {
      const std::size_t k = impl.fn(guarded, 1, 1, std::span<std::uint32_t>(o, n));
      EXPECT_EQ(std::vector<std::uint32_t>(o, o + k), expected) << impl.name << " n=" << n;
    }
  }
}
#endif

TEST(Ch07, HistogramScalar) {
  const std::vector<std::uint32_t> idx = {2, 2, 0, 3, 2};
  std::vector<std::uint32_t> counts = {0, 0, 7, 0};
  histogram_scalar(idx, counts);
  EXPECT_EQ(counts, (std::vector<std::uint32_t>{1, 0, 10, 1}));
}

// 反例测试：断言 gather + 加一 + scatter 在重复索引上丢失更新。
// 如果某天这个测试失败，说明实现被改成了正确算法，或硬件语义与本章描述不符，都需要重新检查。
TEST(Ch07, GatherScatterLosesDuplicates) {
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (!cpu::avx512f()) {
    GTEST_SKIP() << "需要 AVX-512F";
  }
  // 一整块 16 个索引：lane 0 与 lane 1 都是 2，其余 lane 是互不相同的 3..16。
  std::vector<std::uint32_t> idx = {2, 2};
  for (std::uint32_t v = 3; v <= 16; ++v) {
    idx.push_back(v);
  }
  std::vector<std::uint32_t> counts(17, 0), expected(17, 0);
  counts[2] = expected[2] = 7;
  histogram_scalar(idx, expected);
  histogram_gather_scatter_avx512(idx, counts);
  EXPECT_EQ(expected[2], 9u);
  EXPECT_EQ(counts[2], 8u); // 两个 lane 都读到 7，都写回 8
  for (std::uint32_t v = 3; v <= 16; ++v) {
    EXPECT_EQ(counts[v], 1u) << v; // 不重复的索引不受影响
  }
  // 16 个 lane 全是同一个索引：16 次更新只剩 1 次。
  const std::vector<std::uint32_t> same(16, 5);
  std::vector<std::uint32_t> c2(8, 0);
  histogram_gather_scatter_avx512(same, c2);
  EXPECT_EQ(c2[5], 1u);
#else
  GTEST_SKIP() << "AVX-512 gather / scatter 只在 x86 上存在";
#endif
}

TEST(Ch07Exercise, HistogramConflict) {
  test::exercise([] {
    const auto impls = histogram_conflict_impls();
    if (impls.empty()) {
      GTEST_SKIP() << "需要 AVX-512F 与 AVX-512CD";
    }
    std::mt19937 rng(7);
    for (const std::uint32_t buckets : {1u, 3u, 17u, 1000u}) {
      for (const std::size_t n : {0, 15, 16, 17, 100, 4099}) {
        std::vector<std::uint32_t> idx(n);
        for (auto &x : idx) {
          x = static_cast<std::uint32_t>(rng() % buckets); // buckets 小时几乎每块都有重复
        }
        std::vector<std::uint32_t> expected(buckets, 3);
        histogram_scalar(idx, expected);
        for (const auto &impl : impls) {
          std::vector<std::uint32_t> counts(buckets, 3);
          impl.fn(idx, counts);
          EXPECT_EQ(counts, expected) << impl.name << " buckets=" << buckets << " n=" << n;
        }
      }
    }
  });
}

TEST(Ch07Exercise, SelectAosoa) {
  test::exercise([] {
    // 布局：第 i 条记录在 groups[i / 16] 的槽位 i % 16。
    const auto small = random_rows(20, 1000, 1000);
    const auto a = to_aosoa(small);
    ASSERT_EQ(a.size, 20u);
    ASSERT_EQ(a.groups.size(), 2u);
    EXPECT_EQ(a.groups[1].tags[3], small[19].tag);
    EXPECT_EQ(a.groups[1].values[3], small[19].value);
    for (const auto n : lengths) {
      const auto rows = random_rows(n, 3, 3);
      auto in = to_aosoa(rows);
      // 把最后一组的空槽填成必然命中的记录，检查实现不会越过 size。
      for (std::size_t i = n; i < in.groups.size() * group_size; ++i) {
        in.groups[i / group_size].tags[i % group_size] = 1;
        in.groups[i / group_size].values[i % group_size] = 2;
      }
      const auto expected = run(select_aos_scalar, rows, 1, 1);
      for (const auto &impl : select_aosoa_impls()) {
        EXPECT_EQ(select_to_vector(impl.fn, in, n, 1, 1), expected) << impl.name << " n=" << n;
      }
    }
  });
}
