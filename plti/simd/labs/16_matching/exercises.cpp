// 第 16 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include <arm_neon.h>
#endif

namespace simd::ch16 {
std::vector<Match> multi_find_scalar(Bytes, std::span<const Bytes>) {
  todo("multi_find_scalar");
}

// 原生版本：在 x86 上用 cpu::avx512bw() 检查后调用带 target 属性的块函数，
// 在 AArch64 上直接用 NEON。块函数之外的部分（尾部、合并）可以是标量代码。
std::vector<Match> multi_find_native(Bytes, std::span<const Bytes>) {
  todo("multi_find_native");
}

std::pair<std::size_t, std::size_t> rare_byte_offsets(Bytes) { todo("rare_byte_offsets"); }
} // namespace simd::ch16
