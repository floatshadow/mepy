// 第 12 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
// 可以复用 ch02::emit_positions、ch04::structural64_*、ch06::prefix_xor 与本章的 escaped_bitpar。
#include "kernels.hpp"
#include "02_masks/kernels.hpp"
#include "04_classification/kernels.hpp"
#include "06_prefix_state/kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include <arm_neon.h>
#endif

namespace simd::ch12 {
std::vector<std::size_t> csv_separators_scalar(Bytes) { todo("csv_separators_scalar"); }
std::vector<std::size_t> token_starts_scalar(Bytes) { todo("token_starts_scalar"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) std::vector<std::size_t>
csv_separators_avx512(Bytes) {
  todo("csv_separators_avx512");
}

__attribute__((target("avx512f,avx512bw"))) std::vector<std::size_t> token_starts_avx512(Bytes) {
  todo("token_starts_avx512");
}
#elif defined(__aarch64__)
std::vector<std::size_t> csv_separators_neon(Bytes) { todo("csv_separators_neon"); }
std::vector<std::size_t> token_starts_neon(Bytes) { todo("token_starts_neon"); }
#endif
} // namespace simd::ch12
