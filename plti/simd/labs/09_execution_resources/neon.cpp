#if defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include "kernels.hpp"
#include <arm_neon.h>
#include <bit>

namespace simd::ch09 {
namespace {
// 第 4 章查表版：每个 16 字节向量查两次表，四个向量用 movemask64 合成 64 位位图。
struct Lookup {
  uint8x16_t lo_table;
  uint8x16_t hi_table;
  uint8x16_t nibble;

  Lookup()
      : lo_table(vld1q_u8(ch04::structural_tables.lo.data())),
        hi_table(vld1q_u8(ch04::structural_tables.hi.data())), nibble(vdupq_n_u8(0x0F)) {}

  uint8x16_t classify16(uint8x16_t x) const {
    return vtstq_u8(vqtbl1q_u8(lo_table, vandq_u8(x, nibble)),
                    vqtbl1q_u8(hi_table, vshrq_n_u8(x, 4)));
  }
  std::uint64_t operator()(const std::uint8_t *p) const {
    return ch02::movemask64(classify16(vld1q_u8(p)), classify16(vld1q_u8(p + 16)),
                            classify16(vld1q_u8(p + 32)), classify16(vld1q_u8(p + 48)));
  }
};

// 第 4 章比较版：六次 vceqq_u8 后 OR。
struct Compare {
  uint8x16_t c[6];

  Compare()
      : c{vdupq_n_u8(','), vdupq_n_u8(':'), vdupq_n_u8('['), vdupq_n_u8(']'), vdupq_n_u8('{'),
          vdupq_n_u8('}')} {}

  uint8x16_t classify16(uint8x16_t x) const {
    const uint8x16_t a = vorrq_u8(vceqq_u8(x, c[0]), vceqq_u8(x, c[1]));
    const uint8x16_t b = vorrq_u8(vceqq_u8(x, c[2]), vceqq_u8(x, c[3]));
    const uint8x16_t d = vorrq_u8(vceqq_u8(x, c[4]), vceqq_u8(x, c[5]));
    return vorrq_u8(vorrq_u8(a, b), d);
  }
  std::uint64_t operator()(const std::uint8_t *p) const {
    return ch02::movemask64(classify16(vld1q_u8(p)), classify16(vld1q_u8(p + 16)),
                            classify16(vld1q_u8(p + 32)), classify16(vld1q_u8(p + 48)));
  }
};

// 与 x86.cpp 的 count_blocks 相同：每轮 U 块，块 k 的计数进入 acc[k]。
template <class Classify, unsigned U> std::size_t count_blocks(Bytes in) {
  const Classify classify;
  const std::uint8_t *p = in.data();
  const std::size_t n = in.size();
  std::size_t acc[U] = {};
  std::size_t i = 0;
  for (; n - i >= 64 * U; i += 64 * U) {
    // 要求编译器完全展开：不展开时 acc 只能按下标留在栈上（9.3 节）。
#pragma GCC unroll 16
    for (unsigned k = 0; k < U; ++k) {
      acc[k] += static_cast<std::size_t>(std::popcount(classify(p + i + 64 * k)));
    }
  }
  for (; n - i >= 64; i += 64) {
    acc[0] += static_cast<std::size_t>(std::popcount(classify(p + i)));
  }
  std::size_t count = 0;
  for (unsigned k = 0; k < U; ++k) {
    count += acc[k];
  }
  return count + count_structural_scalar(in.subspan(i));
}
} // namespace

std::size_t count_lookup_neon_u1(Bytes in) { return count_blocks<Lookup, 1>(in); }
std::size_t count_lookup_neon_u2(Bytes in) { return count_blocks<Lookup, 2>(in); }
std::size_t count_lookup_neon_u4(Bytes in) { return count_blocks<Lookup, 4>(in); }
std::size_t count_cmp_neon_u1(Bytes in) { return count_blocks<Compare, 1>(in); }
std::size_t count_cmp_neon_u2(Bytes in) { return count_blocks<Compare, 2>(in); }
std::size_t count_cmp_neon_u4(Bytes in) { return count_blocks<Compare, 4>(in); }
} // namespace simd::ch09
#endif
