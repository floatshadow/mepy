#if defined(__x86_64__)
#include "kernels.hpp"
#include <cstring>
#include <immintrin.h>

namespace simd::ch13 {
namespace {
// 末 3 字节的上限：块的最后一个字节 >= C0、倒数第二个 >= E0 或倒数第三个 >= F0 时，
// 序列在块末尾尚未完成。其余位置的上限 FF 永远不会被超过。
constexpr std::array<std::uint8_t, 64> kIncompleteMax64 = [] {
  std::array<std::uint8_t, 64> m{};
  m.fill(0xFF);
  m[61] = 0xF0 - 1;
  m[62] = 0xE0 - 1;
  m[63] = 0xC0 - 1;
  return m;
}();

__attribute__((target("avx512f,avx512bw"))) inline __m512i broadcast16(
    const std::array<std::uint8_t, 16> &t) {
  return _mm512_broadcast_i32x4(_mm_loadu_si128(reinterpret_cast<const __m128i *>(t.data())));
}

// 一块 64 字节的错误向量，非零字节表示违反了某条约束。prev_input 是上一块。
__attribute__((target("avx512f,avx512bw"))) inline __m512i block_errors(__m512i input,
                                                                       __m512i prev_input) {
  // 第 j 个 128 位子块换成输入的第 j - 1 个子块，第 0 个换成上一块的子块 3。
  const __m512i shifted = _mm512_alignr_epi64(input, prev_input, 6);
  // 每个子块内把 shifted 与 input 拼成 32 字节，右移 16 - k 字节得到 k 字节之前的值。
  const __m512i prev1 = _mm512_alignr_epi8(input, shifted, 15);
  const __m512i prev2 = _mm512_alignr_epi8(input, shifted, 14);
  const __m512i prev3 = _mm512_alignr_epi8(input, shifted, 13);

  // vpshufb 只看索引的低 4 位与最高位，所以 16 位移位后要清掉从相邻字节移入的位。
  const __m512i low4 = _mm512_set1_epi8(0x0F);
  const __m512i byte1_high = _mm512_shuffle_epi8(
      broadcast16(kByte1High), _mm512_and_si512(_mm512_srli_epi16(prev1, 4), low4));
  const __m512i byte1_low =
      _mm512_shuffle_epi8(broadcast16(kByte1Low), _mm512_and_si512(prev1, low4));
  const __m512i byte2_high = _mm512_shuffle_epi8(
      broadcast16(kByte2High), _mm512_and_si512(_mm512_srli_epi16(input, 4), low4));
  const __m512i special = _mm512_and_si512(_mm512_and_si512(byte1_high, byte1_low), byte2_high);

  // 饱和减法后只有 prev2 >= E0、prev3 >= F0 的字节最高位为 1：
  // 这些位置必须是三、四字节序列的第三或第四字节。
  const __m512i third = _mm512_subs_epu8(prev2, _mm512_set1_epi8(0xE0 - 0x80));
  const __m512i fourth = _mm512_subs_epu8(prev3, _mm512_set1_epi8(0xF0 - 0x80));
  const __m512i must23 =
      _mm512_and_si512(_mm512_or_si512(third, fourth), _mm512_set1_epi8(char(0x80)));
  // TWO_CONTS 在 bit 7。异或后 bit 7 为 1 表示"需要却没有"或"有却不需要"。
  return _mm512_xor_si512(special, must23);
}

// 处理一块并更新三项跨块状态。
__attribute__((target("avx512f,avx512bw"))) inline void
step(__m512i input, __m512i &prev, __m512i &incomplete, __m512i &error) {
  if (_mm512_movepi8_mask(input) == 0) {
    // 全 ASCII 块不会产生新错误，但不能偿还上一块欠下的 continuation。
    error = _mm512_or_si512(error, incomplete);
    incomplete = _mm512_setzero_si512();
  } else {
    error = _mm512_or_si512(error, block_errors(input, prev));
    incomplete = _mm512_subs_epu8(input, _mm512_loadu_si512(kIncompleteMax64.data()));
  }
  prev = input;
}
} // namespace

__attribute__((target("avx512f,avx512bw"))) bool validate_avx512(Bytes in) {
  const std::size_t n = in.size();
  __m512i prev = _mm512_setzero_si512(); // 输入之前视为 ASCII
  __m512i incomplete = _mm512_setzero_si512();
  __m512i error = _mm512_setzero_si512();
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    step(_mm512_loadu_si512(in.data() + i), prev, incomplete, error);
  }
  if (i < n) {
    // 尾部复制到填零的局部块。0 是 ASCII，不制造错误。截断仍被发现，见正文 13.7 节。
    alignas(64) std::uint8_t tail[64] = {};
    std::memcpy(tail, in.data() + i, n - i);
    step(_mm512_load_si512(tail), prev, incomplete, error);
  }
  error = _mm512_or_si512(error, incomplete);
  return _mm512_test_epi8_mask(error, error) == 0;
}
} // namespace simd::ch13
#endif
