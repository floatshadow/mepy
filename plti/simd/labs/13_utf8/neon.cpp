#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>
#include <cstring>

namespace simd::ch13 {
namespace {
// 与 x86.cpp 的 kIncompleteMax64 相同，只是块长 16。
constexpr std::array<std::uint8_t, 16> kIncompleteMax16 = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, // 0..12
    0xF0 - 1, 0xE0 - 1, 0xC0 - 1};

uint8x16_t block_errors(uint8x16_t input, uint8x16_t prev_input) {
  // vextq_u8(a, b, m) 取 a:b 拼接中从字节 m 起的 16 字节，即 k = 16 - m 字节之前的值。
  const uint8x16_t prev1 = vextq_u8(prev_input, input, 15);
  const uint8x16_t prev2 = vextq_u8(prev_input, input, 14);
  const uint8x16_t prev3 = vextq_u8(prev_input, input, 13);

  // 右移 4 位后的高 nibble 已在 0..15，TBL 不会越界。
  const uint8x16_t byte1_high = vqtbl1q_u8(vld1q_u8(kByte1High.data()), vshrq_n_u8(prev1, 4));
  const uint8x16_t byte1_low =
      vqtbl1q_u8(vld1q_u8(kByte1Low.data()), vandq_u8(prev1, vdupq_n_u8(0x0F)));
  const uint8x16_t byte2_high = vqtbl1q_u8(vld1q_u8(kByte2High.data()), vshrq_n_u8(input, 4));
  const uint8x16_t special = vandq_u8(vandq_u8(byte1_high, byte1_low), byte2_high);

  const uint8x16_t third = vqsubq_u8(prev2, vdupq_n_u8(0xE0 - 0x80));
  const uint8x16_t fourth = vqsubq_u8(prev3, vdupq_n_u8(0xF0 - 0x80));
  const uint8x16_t must23 = vandq_u8(vorrq_u8(third, fourth), vdupq_n_u8(0x80));
  return veorq_u8(special, must23);
}

void step(uint8x16_t input, uint8x16_t &prev, uint8x16_t &incomplete, uint8x16_t &error) {
  if (vmaxvq_u8(input) < 0x80) {
    error = vorrq_u8(error, incomplete);
    incomplete = vdupq_n_u8(0);
  } else {
    error = vorrq_u8(error, block_errors(input, prev));
    incomplete = vqsubq_u8(input, vld1q_u8(kIncompleteMax16.data()));
  }
  prev = input;
}
} // namespace

bool validate_neon(Bytes in) {
  const std::size_t n = in.size();
  uint8x16_t prev = vdupq_n_u8(0);
  uint8x16_t incomplete = vdupq_n_u8(0);
  uint8x16_t error = vdupq_n_u8(0);
  std::size_t i = 0;
  for (; n - i >= 16; i += 16) {
    step(vld1q_u8(in.data() + i), prev, incomplete, error);
  }
  if (i < n) {
    std::uint8_t tail[16] = {};
    std::memcpy(tail, in.data() + i, n - i);
    step(vld1q_u8(tail), prev, incomplete, error);
  }
  error = vorrq_u8(error, incomplete);
  return vmaxvq_u8(error) == 0;
}
} // namespace simd::ch13
#endif
