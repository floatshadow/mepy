// 第 11 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "02_masks/kernels.hpp"
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include <arm_neon.h>
#endif

namespace simd::ch11 {
void Lexer::feed(Bytes) { todo("Lexer::feed"); }
std::vector<Token> Lexer::finish() { todo("Lexer::finish"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) std::size_t string_end_multi_avx512(Bytes,
                                                                                std::size_t) {
  todo("string_end_multi_avx512");
}
#elif defined(__aarch64__)
std::size_t string_end_multi_neon(Bytes, std::size_t) { todo("string_end_multi_neon"); }
#endif
} // namespace simd::ch11
