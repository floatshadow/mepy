#if defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include "kernels.hpp"
#include <arm_neon.h>
#include <bit>

namespace simd::ch04 {
namespace {
// 一个 16 字节向量的分类结果：命中 lane 为 0xFF，其余为 0x00。
uint8x16_t structural16(uint8x16_t x, uint8x16_t lo_table, uint8x16_t hi_table) {
  const uint8x16_t lo = vandq_u8(x, vdupq_n_u8(0x0F));
  // vshrq_n_u8 逐字节移位，高 4 位补 0，结果已经是 0..15。
  const uint8x16_t hi = vshrq_n_u8(x, 4);
  // vtstq_u8：(a & b) != 0 的 lane 置 0xFF。
  return vtstq_u8(vqtbl1q_u8(lo_table, lo), vqtbl1q_u8(hi_table, hi));
}

uint8x16_t structural16_cmp(uint8x16_t x) {
  uint8x16_t m = vceqq_u8(x, vdupq_n_u8(','));
  m = vorrq_u8(m, vceqq_u8(x, vdupq_n_u8(':')));
  m = vorrq_u8(m, vceqq_u8(x, vdupq_n_u8('[')));
  m = vorrq_u8(m, vceqq_u8(x, vdupq_n_u8(']')));
  m = vorrq_u8(m, vceqq_u8(x, vdupq_n_u8('{')));
  return vorrq_u8(m, vceqq_u8(x, vdupq_n_u8('}')));
}

uint8x16_t diagonal16(uint8x16_t x) {
  return vceqq_u8(vshrq_n_u8(x, 4), vandq_u8(x, vdupq_n_u8(0x0F)));
}
} // namespace

std::uint64_t structural64_neon(const std::uint8_t *p) {
  const uint8x16_t lo_table = vld1q_u8(structural_tables.lo.data());
  const uint8x16_t hi_table = vld1q_u8(structural_tables.hi.data());
  return ch02::movemask64(structural16(vld1q_u8(p), lo_table, hi_table),
                          structural16(vld1q_u8(p + 16), lo_table, hi_table),
                          structural16(vld1q_u8(p + 32), lo_table, hi_table),
                          structural16(vld1q_u8(p + 48), lo_table, hi_table));
}

std::uint64_t structural64_cmp_neon(const std::uint8_t *p) {
  return ch02::movemask64(structural16_cmp(vld1q_u8(p)), structural16_cmp(vld1q_u8(p + 16)),
                          structural16_cmp(vld1q_u8(p + 32)), structural16_cmp(vld1q_u8(p + 48)));
}

std::size_t count_structural_neon(Bytes in) {
  const std::size_t n = in.size();
  std::size_t count = 0;
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    count += static_cast<std::size_t>(std::popcount(structural64_neon(in.data() + i)));
  }
  return count + count_structural_scalar(in.subspan(i));
}

std::uint64_t diagonal64_neon(const std::uint8_t *p) {
  return ch02::movemask64(diagonal16(vld1q_u8(p)), diagonal16(vld1q_u8(p + 16)),
                          diagonal16(vld1q_u8(p + 32)), diagonal16(vld1q_u8(p + 48)));
}
} // namespace simd::ch04
#endif
