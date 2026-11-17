#include "count_equal.hpp"
#include "simd/testing.hpp"
#include <cstring>

// 输入末尾紧贴不可访问页。实现若读 p[n] 或更后的字节，进程会收到 SIGSEGV。
// 这里只检查末端；读 p 之前的字节落在同一可读页内，本测试发现不了。
TEST(Ch00GuardPage, InputEndsAtProtectedPage) {
  simd::test::GuardedBuffer guard;
  for (auto b : {simd::Backend::scalar, simd::Backend::autovec, simd::Backend::avx512,
                 simd::Backend::neon}) {
    if (!simd::available(b)) {
      continue;
    }
    auto fn = simd::resolve(b);
    // n=0 时传入的指针指向不可访问页，空输入连一个字节也不能读。
    for (std::size_t n = 0; n <= 129; ++n) {
      std::memset(guard.tail(n), 0, n);
      EXPECT_EQ(fn(guard.tail(n), n, 0), n) << simd::name(b) << " n=" << n;
    }
  }
}
