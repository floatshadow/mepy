#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <random>

using namespace simd;
using namespace simd::ch09;

namespace {
// 一半字节取自标点及其行列邻居，一半是均匀随机字节，与第 4 章的测试分布相同。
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

// 长度取 0..200 的每个值：覆盖 u4 一轮（256 字节）之前的全部整块数与尾部余数。
// 另加三种长输入：(i) 随机字节，(ii) 全是标点，(iii) 不含标点。
// 长输入 64 * 4 * 3 + 64 * 3 + 37 字节，u2 与 u4 都会剩下整块走逐块循环。
void check_counts(const std::vector<Impl<CountFn>> &impls) {
  constexpr std::size_t long_n = 64 * 4 * 3 + 64 * 3 + 37;
  std::vector<std::uint8_t> punct(long_n), none(long_n);
  for (std::size_t i = 0; i < long_n; ++i) {
    punct[i] = static_cast<std::uint8_t>(",:[]{}"[i % 6]);
    none[i] = static_cast<std::uint8_t>('a' + i % 26);
  }
  const auto random = test::random_bytes(70000);
  for (const auto &impl : impls) {
    for (std::size_t n = 0; n <= 200; ++n) {
      const auto in = json_like_bytes(n, static_cast<std::uint32_t>(n));
      EXPECT_EQ(impl.fn(in), count_structural_scalar(in)) << impl.name << " n=" << n;
    }
    EXPECT_EQ(impl.fn(random), count_structural_scalar(random)) << impl.name;
    EXPECT_EQ(impl.fn(punct), long_n) << impl.name;
    EXPECT_EQ(impl.fn(none), 0u) << impl.name;
    // 70000 个 '{'：超过 255 块，检查练习中 8 位 lane 计数器的倒出。
    const std::vector<std::uint8_t> braces(70000, '{');
    EXPECT_EQ(impl.fn(braces), 70000u) << impl.name;
  }
}
} // namespace

TEST(Ch09, ScalarExample) {
  EXPECT_EQ(count_structural_scalar(bytes(R"({"a":[1,2]})")), 6u);
  EXPECT_EQ(count_structural_scalar({}), 0u);
}

TEST(Ch09, CountMatchesScalar) { check_counts(count_structural_impls()); }

#if defined(__unix__) || defined(__APPLE__)
// 输入贴着保护页：任何一轮的整块 load 若越过第 n 个字节就会触发 SIGSEGV。
TEST(Ch09, CountGuardPage) {
  test::GuardedBuffer buf;
  for (const auto &impl : count_structural_impls()) {
    for (std::size_t n = 0; n <= 300; ++n) {
      const auto data = json_like_bytes(n, static_cast<std::uint32_t>(n + 1000));
      std::uint8_t *p = buf.tail(n);
      std::copy(data.begin(), data.end(), p);
      EXPECT_EQ(impl.fn(Bytes(p, n)), count_structural_scalar(data)) << impl.name << " n=" << n;
    }
  }
}
#endif

TEST(Ch09Exercise, MaskInVector) {
  test::exercise([] { check_counts(mask_in_vector_impls()); });
}
