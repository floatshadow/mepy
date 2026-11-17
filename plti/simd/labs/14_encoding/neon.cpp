#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>

namespace simd::ch14 {
namespace {
// 16 个字符到 nibble。ok 在合法字符处为 0xFF。
uint8x16_t hex_nibbles(uint8x16_t c, uint8x16_t &ok) {
  const uint8x16_t digit = vsubq_u8(c, vdupq_n_u8('0'));
  const uint8x16_t letter = vsubq_u8(vorrq_u8(c, vdupq_n_u8(0x20)), vdupq_n_u8('a'));
  const uint8x16_t is_digit = vcleq_u8(digit, vdupq_n_u8(9));
  const uint8x16_t is_letter = vcleq_u8(letter, vdupq_n_u8(5));
  ok = vorrq_u8(is_digit, is_letter);
  return vbslq_u8(is_digit, digit, vaddq_u8(letter, vdupq_n_u8(10)));
}
} // namespace

Decoded decode_hex_neon(Bytes in) {
  const std::size_t n = in.size();
  if (n % 2 != 0) {
    return std::nullopt;
  }
  std::vector<std::uint8_t> out(n / 2);
  uint8x16_t all_ok = vdupq_n_u8(0xFF);
  std::size_t i = 0;
  for (; n - i >= 32; i += 32) {
    // LD2：偶数位置的字符（高 nibble）进 val[0]，奇数位置的字符（低 nibble）进 val[1]。
    const uint8x16x2_t c = vld2q_u8(in.data() + i);
    uint8x16_t ok_hi, ok_lo;
    const uint8x16_t hi = hex_nibbles(c.val[0], ok_hi);
    const uint8x16_t lo = hex_nibbles(c.val[1], ok_lo);
    all_ok = vandq_u8(all_ok, vandq_u8(ok_hi, ok_lo));
    // SLI：hi 左移 4 位插入 lo，保留 lo 的低 4 位。
    vst1q_u8(out.data() + i / 2, vsliq_n_u8(lo, hi, 4));
  }
  // 横向归约放在循环外，每次调用只做一次。
  if (vminvq_u8(all_ok) != 0xFF || !hex_decode_into_scalar(in.subspan(i), out.data() + i / 2)) {
    return std::nullopt;
  }
  return out;
}

namespace {
// 16 个字符到 sextet。TBL 查 ASCII 0..63，TBX 用 c - 64 查 64..127；
// c < 64 时 c - 64 回绕到 >= 192，TBX 保留 TBL 的结果。
uint8x16_t base64_sextets(uint8x16_t c, const uint8x16x4_t &lo, const uint8x16x4_t &hi) {
  return vqtbx4q_u8(vqtbl4q_u8(lo, c), hi, vsubq_u8(c, vdupq_n_u8(64)));
}
} // namespace

Decoded decode_base64_neon(Bytes in) {
  if (in.size() % 4 != 0) {
    return std::nullopt;
  }
  std::vector<std::uint8_t> out(in.size() / 4 * 3);
  const std::size_t last = in.empty() ? 0 : in.size() - 4;
  const uint8x16x4_t table_lo = vld1q_u8_x4(kBase64Table.data());
  const uint8x16x4_t table_hi = vld1q_u8_x4(kBase64Table.data() + 64);
  uint8x16_t bad = vdupq_n_u8(0);
  std::size_t i = 0;
  for (; last - i >= 64; i += 64) {
    // LD4：字符 4j + k 进 val[k] 的 lane j，四个向量依次是各组的 a、b、c、d。
    const uint8x16x4_t c = vld4q_u8(in.data() + i);
    const uint8x16_t a = base64_sextets(c.val[0], table_lo, table_hi);
    const uint8x16_t b = base64_sextets(c.val[1], table_lo, table_hi);
    const uint8x16_t s2 = base64_sextets(c.val[2], table_lo, table_hi);
    const uint8x16_t d = base64_sextets(c.val[3], table_lo, table_hi);
    // 非法字符的 sextet 或字符本身的最高位为 1。
    bad = vorrq_u8(bad, vorrq_u8(vorrq_u8(a, c.val[0]), vorrq_u8(b, c.val[1])));
    bad = vorrq_u8(bad, vorrq_u8(vorrq_u8(s2, c.val[2]), vorrq_u8(d, c.val[3])));
    uint8x16x3_t x;
    x.val[0] = vorrq_u8(vshlq_n_u8(a, 2), vshrq_n_u8(b, 4));
    x.val[1] = vorrq_u8(vshlq_n_u8(b, 4), vshrq_n_u8(s2, 2));
    x.val[2] = vorrq_u8(vshlq_n_u8(s2, 6), d);
    // ST3：x0、x1、x2 的 lane j 交错写到输出 3j、3j + 1、3j + 2。
    vst3q_u8(out.data() + i / 4 * 3, x);
  }
  if (vmaxvq_u8(bad) & 0x80) {
    return std::nullopt;
  }
  return base64_finish_scalar(in, i, std::move(out));
}
} // namespace simd::ch14
#endif
