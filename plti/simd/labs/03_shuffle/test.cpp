#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <numeric>

using namespace simd;
using namespace simd::ch03;

namespace {
template <class A> A iota_array(int start = 0) {
  A a{};
  std::iota(a.begin(), a.end(), static_cast<typename A::value_type>(start));
  return a;
}

template <class A> A random_array(std::uint32_t seed) {
  const auto bytes = test::random_bytes(sizeof(A), seed);
  A a{};
  std::copy_n(bytes.data(), sizeof(A), reinterpret_cast<std::uint8_t *>(a.data()));
  return a;
}

Block64 broadcast64(std::uint8_t k) {
  Block64 a{};
  a.fill(k);
  return a;
}

Block16 broadcast16(std::uint8_t k) {
  Block16 a{};
  a.fill(k);
  return a;
}
} // namespace

// 用 x = [0, 1, 2, ...] 验证重排：输出就是索引表本身。
TEST(Ch03, PermuteIotaShowsIndexMap) {
  const auto x = iota_array<std::array<std::uint8_t, 8>>();
  const std::array<std::uint8_t, 8> reverse = {7, 6, 5, 4, 3, 2, 1, 0};
  const std::array<std::uint8_t, 8> swap_pairs = {1, 0, 3, 2, 5, 4, 7, 6};
  const std::array<std::uint8_t, 8> rotate_left = {1, 2, 3, 4, 5, 6, 7, 0};
  for (const auto &index : {reverse, swap_pairs, rotate_left}) {
    std::array<std::uint8_t, 8> y{};
    permute_scalar(x, index, y);
    EXPECT_EQ(y, index);
  }
  // 索引表按输出位置读：y[i] = x[index[i]]。循环左移的表得到左移，不是右移。
  const auto x10 = iota_array<std::array<std::uint8_t, 8>>(10);
  std::array<std::uint8_t, 8> y{};
  permute_scalar(x10, rotate_left, y);
  const std::array<std::uint8_t, 8> expected = {11, 12, 13, 14, 15, 16, 17, 10};
  EXPECT_EQ(y, expected);
}

TEST(Ch03, Reverse64) {
  const auto iota = iota_array<Block64>();
  for (const auto &impl : reverse64_impls()) {
    const Block64 y = impl.fn(iota);
    for (std::size_t i = 0; i < 64; ++i) {
      EXPECT_EQ(y[i], 63 - i) << impl.name << " i=" << i;
    }
    for (std::uint32_t seed = 1; seed <= 4; ++seed) {
      const auto x = random_array<Block64>(seed);
      EXPECT_EQ(impl.fn(x), reverse64_scalar(x)) << impl.name << " seed=" << seed;
      EXPECT_EQ(impl.fn(impl.fn(x)), x) << impl.name << " seed=" << seed;
    }
  }
}

// 3.2 节：把 16 字节反转表复制四次只得到局部反转，位置 0 去了 15 而不是 63。
TEST(Ch03, LocalReverseIsNotWholeReverse) {
  Block64 rev16{};
  for (std::size_t i = 0; i < 64; ++i) {
    rev16[i] = static_cast<std::uint8_t>(15 - i % 16);
  }
  const Block64 local = pshufb_model(iota_array<Block64>(), rev16);
  EXPECT_EQ(local[15], 0);
  EXPECT_EQ(local[0], 15);
  EXPECT_EQ(local[16], 31);
  EXPECT_EQ(local[63], 48);
}

// 学习测试：同一个索引字节在 vpshufb、vpermb、TBL、TBX 下的输出。
// 表中位置 j 的值是 100 + j，因此输出 0 与"选中位置 0"可以区分。
TEST(Ch03, OutOfRangeIndexSemantics) {
  const Block64 table64 = iota_array<Block64>(100);
  const Block16 table16 = iota_array<Block16>(100);
  const std::uint8_t ks[] = {15, 16, 31, 63, 128};
  // vpshufb：位置 0 在子块 0，位置 32 在子块 2。
  const int pshufb_at0[] = {115, 100, 115, 115, 0};
  const int pshufb_at32[] = {147, 132, 147, 147, 0};
  const int vpermb_any[] = {115, 116, 131, 163, 100};
  const int tbl_any[] = {115, 0, 0, 0, 0};
  const int tbx_any[] = {115, 0xEE, 0xEE, 0xEE, 0xEE}; // dest 全为 0xEE
  for (std::size_t t = 0; t < std::size(ks); ++t) {
    const std::uint8_t k = ks[t];
    for (const auto &impl : pshufb_impls()) {
      const Block64 y = impl.fn(table64, broadcast64(k));
      EXPECT_EQ(y[0], pshufb_at0[t]) << impl.name << " k=" << int{k};
      EXPECT_EQ(y[32], pshufb_at32[t]) << impl.name << " k=" << int{k};
    }
    for (const auto &impl : vpermb_impls()) {
      const Block64 y = impl.fn(table64, broadcast64(k));
      EXPECT_EQ(y[0], vpermb_any[t]) << impl.name << " k=" << int{k};
      EXPECT_EQ(y[32], vpermb_any[t]) << impl.name << " k=" << int{k};
    }
    for (const auto &impl : tbl_impls()) {
      EXPECT_EQ(impl.fn(table16, broadcast16(k))[5], tbl_any[t]) << impl.name << " k=" << int{k};
    }
    for (const auto &impl : tbx_impls()) {
      const Block16 y = impl.fn(broadcast16(0xEE), table16, broadcast16(k));
      EXPECT_EQ(y[5], tbx_any[t]) << impl.name << " k=" << int{k};
    }
  }
}

// 原生指令与标量模型在全部 256 个索引字节上一致（四个块，每块 64 个不同索引）。
TEST(Ch03, ShuffleModelsMatchNativeOnAllIndices) {
  const auto table64 = random_array<Block64>(7);
  const auto table16 = random_array<Block16>(8);
  const auto dest = random_array<Block16>(9);
  for (int b = 0; b < 4; ++b) {
    const Block64 index = iota_array<Block64>(64 * b);
    for (const auto &impl : pshufb_impls()) {
      EXPECT_EQ(impl.fn(table64, index), pshufb_model(table64, index)) << impl.name;
    }
    for (const auto &impl : vpermb_impls()) {
      EXPECT_EQ(impl.fn(table64, index), vpermb_model(table64, index)) << impl.name;
    }
  }
  for (int b = 0; b < 16; ++b) {
    const Block16 index = iota_array<Block16>(16 * b);
    for (const auto &impl : tbl_impls()) {
      EXPECT_EQ(impl.fn(table16, index), tbl_model(table16, index)) << impl.name;
    }
    for (const auto &impl : tbx_impls()) {
      EXPECT_EQ(impl.fn(dest, table16, index), tbx_model(dest, table16, index)) << impl.name;
    }
  }
}

// 3.3 节：TBL 查表 0，再用 k - 16 对表 1 做 TBX，效果等于查 32 字节的拼接表。
// k < 16 时 k - 16 回绕到 240 以上，TBX 保留 TBL 的结果。
TEST(Ch03, TbxChainsTwoTables) {
  const Block16 table0 = iota_array<Block16>(100);
  const Block16 table1 = iota_array<Block16>(200);
  const auto tbls = tbl_impls();
  const auto tbxs = tbx_impls();
  ASSERT_EQ(tbls.size(), tbxs.size());
  for (std::size_t t = 0; t < tbls.size(); ++t) {
    for (int half = 0; half < 2; ++half) {
      const Block16 k = iota_array<Block16>(16 * half); // k = 0..15 或 16..31
      Block16 k16{};
      for (std::size_t i = 0; i < 16; ++i) {
        k16[i] = static_cast<std::uint8_t>(k[i] - 16);
      }
      const Block16 y = tbxs[t].fn(tbls[t].fn(table0, k), table1, k16);
      for (std::size_t i = 0; i < 16; ++i) {
        const int expected = k[i] < 16 ? 100 + k[i] : 200 + (k[i] - 16);
        EXPECT_EQ(y[i], expected) << tbls[t].name << " k=" << int{k[i]};
      }
    }
  }
}

TEST(Ch03, Transpose4x4) {
  for (const auto &impl : transpose4x4_impls()) {
    Matrix4 m = iota_array<Matrix4>();
    impl.fn(m);
    for (std::size_t r = 0; r < 4; ++r) {
      for (std::size_t c = 0; c < 4; ++c) {
        EXPECT_EQ(m[4 * r + c], 4 * c + r) << impl.name << " r=" << r << " c=" << c;
      }
    }
    const auto x = random_array<Matrix4>(3);
    Matrix4 expected = x, y = x;
    transpose4x4_scalar(expected);
    impl.fn(y);
    EXPECT_EQ(y, expected) << impl.name;
    impl.fn(y);
    EXPECT_EQ(y, x) << impl.name << " 转置两次应恢复原数据";
  }
}

TEST(Ch03Exercise, ReverseBytes) {
  test::exercise([] {
    for (const auto &impl : reverse_bytes_impls()) {
      // 长度 0..200 覆盖：不足一块、恰好一块、首尾两块之间的重叠中段。
      for (std::size_t n = 0; n <= 200; ++n) {
        auto buf = test::random_bytes(n, static_cast<std::uint32_t>(n));
        auto expected = buf;
        std::reverse(expected.begin(), expected.end());
        impl.fn(buf);
        EXPECT_EQ(buf, expected) << impl.name << " n=" << n;
      }
    }
  });
}

#if defined(__unix__) || defined(__APPLE__)
// 缓冲区紧贴不可访问页：越过末尾的整块读写会触发 SIGSEGV。
TEST(Ch03Exercise, ReverseBytesGuardPage) {
  test::exercise([] {
    test::GuardedBuffer guard;
    for (const auto &impl : reverse_bytes_impls()) {
      for (std::size_t n = 0; n <= 200; ++n) {
        const auto data = test::random_bytes(n, 77);
        std::uint8_t *p = guard.tail(n);
        std::copy(data.begin(), data.end(), p);
        impl.fn(MutableBytes(p, n));
        EXPECT_TRUE(std::equal(data.rbegin(), data.rend(), p)) << impl.name << " n=" << n;
      }
    }
  });
}
#endif

TEST(Ch03Exercise, Transpose8x8U16) {
  test::exercise([] {
    for (const auto &impl : transpose8x8_u16_impls()) {
      Matrix8 m = iota_array<Matrix8>();
      impl.fn(m);
      for (std::size_t r = 0; r < 8; ++r) {
        for (std::size_t c = 0; c < 8; ++c) {
          EXPECT_EQ(m[8 * r + c], 8 * c + r) << impl.name << " r=" << r << " c=" << c;
        }
      }
      const auto x = random_array<Matrix8>(5);
      Matrix8 y = x;
      impl.fn(y);
      impl.fn(y);
      EXPECT_EQ(y, x) << impl.name << " 转置两次应恢复原数据";
    }
  });
}
