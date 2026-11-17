#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>

namespace simd::ch18 {
bool decode_neon(EncodedView in, std::span<std::uint32_t> out) {
  if (!decode_fits(in, out)) {
    return false;
  }
  const std::uint8_t *data = in.data.data();
  const std::size_t size = in.data.size();
  const std::size_t full = in.count / 4;
  std::size_t g = 0;
  std::size_t offset = 0;
  for (; g < full && size - offset >= 16; ++g) {
    const std::uint8_t c = in.controls[g];
    const uint8x16_t x = vld1q_u8(data + offset);
    // TBL 对 >= 16 的索引（表中的 0xFF）输出 0。小端下字节 4j..4j+3 就是第 j 个 uint32。
    const uint8x16_t y = vqtbl1q_u8(x, vld1q_u8(shuffle_table[c].data()));
    vst1q_u32(out.data() + 4 * g, vreinterpretq_u32_u8(y));
    offset += length_table[c];
  }
  return decode_from_scalar(in, g, offset, out);
}
} // namespace simd::ch18
#endif
