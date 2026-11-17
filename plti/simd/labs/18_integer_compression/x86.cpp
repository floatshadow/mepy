#if defined(__x86_64__)
#include "kernels.hpp"
#include <immintrin.h>

namespace simd::ch18 {
__attribute__((target("ssse3"))) bool decode_ssse3(EncodedView in, std::span<std::uint32_t> out) {
  if (!decode_fits(in, out)) {
    return false;
  }
  const std::uint8_t *data = in.data.data();
  const std::size_t size = in.data.size();
  const std::size_t full = in.count / 4; // 不足四个的末组留给标量
  std::size_t g = 0;
  std::size_t offset = 0;
  // 每组读 16 字节、只用 length_table[c] <= 16 字节，所以要求剩余数据至少 16 字节。
  // 这一条件同时保证本组数据不截断，循环内不再检查。
  for (; g < full && size - offset >= 16; ++g) {
    const std::uint8_t c = in.controls[g];
    const __m128i x = _mm_loadu_si128(reinterpret_cast<const __m128i *>(data + offset));
    const __m128i shuf =
        _mm_loadu_si128(reinterpret_cast<const __m128i *>(shuffle_table[c].data()));
    _mm_storeu_si128(reinterpret_cast<__m128i *>(out.data() + 4 * g), _mm_shuffle_epi8(x, shuf));
    offset += length_table[c]; // 跨组的循环携带依赖只有这一条加法
  }
  return decode_from_scalar(in, g, offset, out);
}
} // namespace simd::ch18
#endif
