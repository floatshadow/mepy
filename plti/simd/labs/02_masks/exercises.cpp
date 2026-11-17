// 第 2 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include "neon_mask.hpp"
#include <arm_neon.h>
#endif

namespace simd::ch02 {
std::vector<std::size_t> find_all_of_scalar(Bytes, Bytes) { todo("find_all_of_scalar"); }

std::size_t positions_of(std::uint64_t, std::size_t, std::size_t *) { todo("positions_of"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) std::vector<std::size_t>
find_all_of_avx512(Bytes, Bytes) {
  todo("find_all_of_avx512");
}
#elif defined(__aarch64__)
std::vector<std::size_t> find_all_of_neon(Bytes, Bytes) { todo("find_all_of_neon"); }
#endif

std::size_t count_of_scalar(Bytes, Bytes) { todo("count_of_scalar"); }
std::size_t count_of_native(Bytes, Bytes) { todo("count_of_native"); }
} // namespace simd::ch02
