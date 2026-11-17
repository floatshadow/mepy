#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <string>

using namespace simd;
using namespace simd::ch22;

namespace {
bool has_impl(std::string_view name) {
  for (const auto &impl : count_equal_impls()) {
    if (impl.name == name) {
      return true;
    }
  }
  return false;
}
} // namespace

// 与 std::count 做差分测试。长度 0..129 覆盖 16 与 64 字节块边界前后，再加几个长输入；
// 偏移覆盖对齐与非对齐起点；四个 needle 含 0（填充值）与有符号字节边界 127、128。
TEST(Ch22, LengthsOffsetsAndNeedles) {
  std::vector<std::size_t> lengths;
  for (std::size_t n = 0; n <= 129; ++n) {
    lengths.push_back(n);
  }
  lengths.insert(lengths.end(), {255, 256, 257, 1000});
  for (const auto &impl : count_equal_impls()) {
    EXPECT_EQ(impl.fn(nullptr, 0, 0), 0u) << impl.name;
    for (const auto n : lengths) {
      for (const std::size_t offset : {0, 1, 31, 63}) {
        std::vector<std::uint8_t> storage(n + 64);
        auto *p = storage.data() + offset;
        for (unsigned distribution = 0; distribution < 3; ++distribution) {
          const auto random = test::random_bytes(n, static_cast<std::uint32_t>(n));
          for (std::size_t i = 0; i < n; ++i) {
            p[i] = distribution == 0 ? 0 : distribution == 1 ? 255 : random[i];
          }
          for (const std::uint8_t needle : {0, 127, 128, 255}) {
            const auto expected = static_cast<std::size_t>(std::count(p, p + n, needle));
            EXPECT_EQ(impl.fn(p, n, needle), expected)
                << impl.name << " n=" << n << " offset=" << offset << " dist=" << distribution
                << " needle=" << int{needle};
          }
        }
      }
    }
  }
}

// 输入中没有 0，统计 0 字节的个数必须为 0。缓冲策略的填充值与 masked load 置零的
// lane 都是 0，漏掉 valid mask 时每个长度的尾部都会多数出 64 - r（NEON 为 16 - r）个。
TEST(Ch22, FillValueIsNotCounted) {
  for (const auto &impl : count_equal_impls()) {
    for (std::size_t n = 0; n <= 129; ++n) {
      const std::vector<std::uint8_t> ones(n, 1);
      EXPECT_EQ(impl.fn(ones.data(), n, 0), 0u) << impl.name << " n=" << n;
      EXPECT_EQ(impl.fn(ones.data(), n, 1), n) << impl.name << " n=" << n;
    }
  }
}

// 输入末尾紧贴不可访问页。整块 load 越过末尾时进程收到 SIGSEGV。
// masked load 与 SVE 的 predicated load 都会把地址推到页尾之后，只有被 mask 掉的
// 元素不访问内存时，这个测试才能通过。
TEST(Ch22, GuardPage) {
  test::GuardedBuffer guard;
  for (const auto &impl : count_equal_impls()) {
    for (std::size_t n = 0; n <= 129; ++n) {
      auto *p = guard.tail(n);
      for (std::size_t i = 0; i < n; ++i) {
        p[i] = static_cast<std::uint8_t>(i % 3);
      }
      const auto expected = static_cast<std::size_t>(std::count(p, p + n, 0));
      EXPECT_EQ(impl.fn(p, n, 0), expected) << impl.name << " n=" << n;
    }
  }
}

// 实现列表与检测结果一致：检测失败的后端不出现，检测通过的后端都出现。
TEST(Ch22, ImplsFollowDetection) {
  EXPECT_TRUE(has_impl("scalar"));
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  EXPECT_EQ(has_impl("tail_masked_avx512"), cpu::avx512bw());
  EXPECT_EQ(has_impl("tail_scalar_avx512"), available(Backend::avx512));
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  EXPECT_TRUE(has_impl("tail_buffer_neon"));
  EXPECT_EQ(has_impl("sve"), cpu::sve());
#endif
}

// 只在 SVE 可用时运行。打印本进程的向量长度，qemu 下用 -cpu max,sveN=on 改变它。
TEST(Ch22, SveVectorLength) {
#if !defined(__aarch64__)
  GTEST_SKIP() << "sve.cpp 只在 AArch64 上编译";
#else
  if (!cpu::sve()) {
    GTEST_SKIP() << "当前 CPU 或构建不支持 SVE";
  }
  const std::size_t vl = sve_vector_bytes();
  std::cout << "[   INFO   ] svcntb() = " << vl << " 字节\n";
  EXPECT_EQ(vl % 16, 0u);
  EXPECT_GE(vl, 16u);
  EXPECT_LE(vl, 256u);
#endif
}

TEST(Ch22Exercise, PortAKernel) {
  test::exercise([] {
    EXPECT_TRUE(lower_ascii_available(Backend::automatic));
    EXPECT_TRUE(lower_ascii_available(Backend::scalar));
    EXPECT_FALSE(lower_ascii_available(Backend::autovec));
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
    EXPECT_EQ(lower_ascii_available(Backend::avx512), cpu::avx512bw());
    EXPECT_FALSE(lower_ascii_available(Backend::neon));
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
    EXPECT_FALSE(lower_ascii_available(Backend::avx512));
    EXPECT_TRUE(lower_ascii_available(Backend::neon));
#endif
    for (const auto b : {Backend::automatic, Backend::scalar, Backend::autovec, Backend::avx512,
                         Backend::neon}) {
      if (!lower_ascii_available(b)) {
        EXPECT_THROW(resolve_lower_ascii(b), std::invalid_argument) << name(b);
        continue;
      }
      LowerFn *fn = resolve_lower_ascii(b);
      ASSERT_NE(fn, nullptr) << name(b);
      for (const std::size_t n : {0, 1, 15, 16, 17, 63, 64, 65, 129, 1000}) {
        const auto in = test::random_bytes(n);
        std::vector<std::uint8_t> expected(n), out(n);
        ch01::lower_ascii_scalar(in, expected);
        fn(in, out);
        EXPECT_EQ(out, expected) << name(b) << " n=" << n;
      }
    }
    // automatic 不能比可用的最好后端更差：有 avx512 时选 avx512。
    if (lower_ascii_available(Backend::avx512)) {
      EXPECT_EQ(resolve_lower_ascii(), resolve_lower_ascii(Backend::avx512));
    } else if (lower_ascii_available(Backend::neon)) {
      EXPECT_EQ(resolve_lower_ascii(), resolve_lower_ascii(Backend::neon));
    }
    // NOLINTNEXTLINE(clang-analyzer-optin.core.EnumCastOutOfRange)
    EXPECT_THROW(resolve_lower_ascii(static_cast<Backend>(99)), std::invalid_argument);
  });
}
