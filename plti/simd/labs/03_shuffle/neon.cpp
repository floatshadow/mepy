#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>

namespace simd::ch03 {
namespace {
// 16 字节整体反转：先反转每个 64 位半边，再交换两个半边。
uint8x16_t reverse16(uint8x16_t v) {
  const uint8x16_t r = vrev64q_u8(v); // [7..0, 15..8]
  return vextq_u8(r, r, 8);           // [15..8, 7..0]
}
} // namespace

Block64 reverse64_neon(const Block64 &in) {
  Block64 out;
  // 输入第 k 个 16 字节向量反转后，写到输出的第 3 - k 个位置。
  for (std::size_t k = 0; k < 4; ++k) {
    vst1q_u8(out.data() + 16 * (3 - k), reverse16(vld1q_u8(in.data() + 16 * k)));
  }
  return out;
}

Block16 tbl_neon(const Block16 &table, const Block16 &index) {
  Block16 out;
  vst1q_u8(out.data(), vqtbl1q_u8(vld1q_u8(table.data()), vld1q_u8(index.data())));
  return out;
}

Block16 tbx_neon(const Block16 &dest, const Block16 &table, const Block16 &index) {
  Block16 out;
  const uint8x16_t d = vld1q_u8(dest.data());
  vst1q_u8(out.data(), vqtbx1q_u8(d, vld1q_u8(table.data()), vld1q_u8(index.data())));
  return out;
}

void transpose4x4_neon(Matrix4 &m) {
  const uint32x4_t r0 = vld1q_u32(m.data() + 0); // [a0 b0 c0 d0]
  const uint32x4_t r1 = vld1q_u32(m.data() + 4); // [a1 b1 c1 d1]
  const uint32x4_t r2 = vld1q_u32(m.data() + 8);
  const uint32x4_t r3 = vld1q_u32(m.data() + 12);
  // 第一层：32 位 trn 交换行号与列号的低位。
  const uint32x4x2_t t01 = vtrnq_u32(r0, r1); // [a0 a1 c0 c1], [b0 b1 d0 d1]
  const uint32x4x2_t t23 = vtrnq_u32(r2, r3); // [a2 a3 c2 c3], [b2 b3 d2 d3]
  // 第二层：按 64 位半边拼接，交换行号与列号的高位。
  vst1q_u32(m.data() + 0, vcombine_u32(vget_low_u32(t01.val[0]), vget_low_u32(t23.val[0])));
  vst1q_u32(m.data() + 4, vcombine_u32(vget_low_u32(t01.val[1]), vget_low_u32(t23.val[1])));
  vst1q_u32(m.data() + 8, vcombine_u32(vget_high_u32(t01.val[0]), vget_high_u32(t23.val[0])));
  vst1q_u32(m.data() + 12, vcombine_u32(vget_high_u32(t01.val[1]), vget_high_u32(t23.val[1])));
}
} // namespace simd::ch03
#endif
