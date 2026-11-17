// 第 15 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch15 {
Parsed parse_u64_stop_scalar(Bytes) { todo("parse_u64_stop_scalar"); }
Parsed parse_u64_stop_fast(Bytes) { todo("parse_u64_stop_fast"); }

Batch8 parse8_batch_scalar(const unsigned char *) { todo("parse8_batch_scalar"); }

#if defined(__x86_64__)
__attribute__((target("avx512f,avx512bw"))) Batch8 parse8_batch_avx512(const unsigned char *) {
  todo("parse8_batch_avx512");
}
#elif defined(__aarch64__)
Batch8 parse8_batch_neon(const unsigned char *) { todo("parse8_batch_neon"); }
#endif
} // namespace simd::ch15
