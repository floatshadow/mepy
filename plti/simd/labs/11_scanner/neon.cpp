#if defined(__aarch64__)
#include "02_masks/neon_mask.hpp"
#include "kernels.hpp"
#include <arm_neon.h>
#include <bit>

namespace simd::ch11 {
namespace {
// ev 的每个 lane 是 0xFF（事件）或 0x00。块中没有事件时返回 16，否则返回首个事件的 lane。
std::size_t first_event(uint8x16_t ev) {
  if (vmaxvq_u8(ev) == 0) {
    return 16;
  }
  return static_cast<std::size_t>(std::countr_zero(ch02::nibble_mask(ev))) / 4;
}
} // namespace

std::size_t skip_ident_neon(Bytes input, std::size_t from) {
  const std::size_t n = input.size();
  const uint8x16_t lo_table = vld1q_u8(ident_tables.lo.data());
  const uint8x16_t hi_table = vld1q_u8(ident_tables.hi.data());
  std::size_t i = from;
  for (; n - i >= 16; i += 16) {
    const uint8x16_t x = vld1q_u8(input.data() + i);
    const uint8x16_t in_class = vtstq_u8(vqtbl1q_u8(lo_table, vandq_u8(x, vdupq_n_u8(0x0F))),
                                         vqtbl1q_u8(hi_table, vshrq_n_u8(x, 4)));
    // 事件是类外字节，所以取反。
    const std::size_t k = first_event(vmvnq_u8(in_class));
    if (k != 16) {
      return i + k;
    }
  }
  return skip_ident_scalar(input, i);
}

std::size_t skip_string_neon(Bytes input, std::size_t from) {
  const std::size_t n = input.size();
  const uint8x16_t quote = vdupq_n_u8('"');
  const uint8x16_t backslash = vdupq_n_u8('\\');
  std::size_t i = from;
  for (; n - i >= 16; i += 16) {
    const uint8x16_t x = vld1q_u8(input.data() + i);
    const std::size_t k = first_event(vorrq_u8(vceqq_u8(x, quote), vceqq_u8(x, backslash)));
    if (k != 16) {
      return i + k;
    }
  }
  return skip_string_scalar(input, i);
}

std::size_t skip_line_neon(Bytes input, std::size_t from) {
  const std::size_t n = input.size();
  const uint8x16_t lf = vdupq_n_u8('\n');
  std::size_t i = from;
  for (; n - i >= 16; i += 16) {
    const std::size_t k = first_event(vceqq_u8(vld1q_u8(input.data() + i), lf));
    if (k != 16) {
      return i + k;
    }
  }
  return skip_line_scalar(input, i);
}
} // namespace simd::ch11
#endif
