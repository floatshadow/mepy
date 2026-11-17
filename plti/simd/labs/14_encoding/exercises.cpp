// 第 14 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch14 {
void encode_hex_scalar(Bytes, MutableBytes) { todo("encode_hex_scalar"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) void encode_hex_avx512(Bytes, MutableBytes) {
  todo("encode_hex_avx512");
}
#elif defined(__aarch64__)
void encode_hex_neon(Bytes, MutableBytes) { todo("encode_hex_neon"); }
#endif

Decoded decode_base64_skip_whitespace(Bytes) { todo("decode_base64_skip_whitespace"); }
} // namespace simd::ch14
