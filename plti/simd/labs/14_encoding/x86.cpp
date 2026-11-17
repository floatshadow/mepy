#if defined(__x86_64__)
#include "kernels.hpp"
#include <immintrin.h>

namespace simd::ch14 {
namespace {
// 输出字节 j 属于第 j / 3 组；组内 32 位值的字节 2、1、0 依次是 x0、x1、x2。
constexpr std::array<std::uint8_t, 64> kPack48 = [] {
  std::array<std::uint8_t, 64> t{};
  for (std::size_t j = 0; j < 48; ++j) {
    t[j] = static_cast<std::uint8_t>(4 * (j / 3) + 2 - j % 3);
  }
  return t;
}();
} // namespace

__attribute__((target("avx512f,avx512bw"))) Decoded decode_hex_avx512(Bytes in) {
  const std::size_t n = in.size();
  if (n % 2 != 0) {
    return std::nullopt;
  }
  std::vector<std::uint8_t> out(n / 2);
  const __m512i zero_char = _mm512_set1_epi8('0');
  const __m512i case_bit = _mm512_set1_epi8(0x20);
  const __m512i a_char = _mm512_set1_epi8('a');
  const __m512i nine = _mm512_set1_epi8(9);
  const __m512i five = _mm512_set1_epi8(5);
  const __m512i ten = _mm512_set1_epi8(10);
  const __m512i weights = _mm512_set1_epi16(0x0110); // 低地址字节乘 16，高地址字节乘 1
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    const __m512i c = _mm512_loadu_si512(in.data() + i);
    const __m512i digit = _mm512_sub_epi8(c, zero_char);
    const __m512i letter = _mm512_sub_epi8(_mm512_or_si512(c, case_bit), a_char);
    const __mmask64 is_digit = _mm512_cmple_epu8_mask(digit, nine);
    const __mmask64 is_letter = _mm512_cmple_epu8_mask(letter, five);
    if ((is_digit | is_letter) != ~__mmask64{0}) {
      return std::nullopt;
    }
    // is_digit 为 1 的 lane 取 digit，其余取 letter + 10。
    const __m512i v = _mm512_mask_blend_epi8(is_digit, _mm512_add_epi8(letter, ten), digit);
    // 每个 16 位 lane 得到 hi * 16 + lo <= 255，截断收窄不丢信息。
    const __m512i pairs = _mm512_maddubs_epi16(v, weights);
    _mm256_storeu_si256(reinterpret_cast<__m256i *>(out.data() + i / 2),
                        _mm512_cvtepi16_epi8(pairs));
  }
  if (!hex_decode_into_scalar(in.subspan(i), out.data() + i / 2)) {
    return std::nullopt;
  }
  return out;
}

__attribute__((target("avx512f,avx512bw,avx512vbmi"))) Decoded decode_base64_avx512(Bytes in) {
  if (in.size() % 4 != 0) {
    return std::nullopt;
  }
  std::vector<std::uint8_t> out(in.size() / 4 * 3);
  // 末组可能含 padding，留给标量；向量循环只处理末组之前的完整 64 字符块。
  const std::size_t last = in.empty() ? 0 : in.size() - 4;
  const __m512i table_lo = _mm512_loadu_si512(kBase64Table.data());      // ASCII 0..63
  const __m512i table_hi = _mm512_loadu_si512(kBase64Table.data() + 64); // ASCII 64..127
  const __m512i merge_ab = _mm512_set1_epi32(0x01400140);
  const __m512i merge_abcd = _mm512_set1_epi32(0x00011000);
  const __m512i pack = _mm512_loadu_si512(kPack48.data());
  const __mmask64 low48 = (__mmask64{1} << 48) - 1;
  std::size_t i = 0;
  for (; last - i >= 64; i += 64) {
    const __m512i c = _mm512_loadu_si512(in.data() + i);
    // 索引第 6 位选 table_hi，第 7 位被忽略：>= 0x80 的字节靠与 c 的 OR 检出。
    const __m512i s = _mm512_permutex2var_epi8(table_lo, c, table_hi);
    if (_mm512_movepi8_mask(_mm512_or_si512(s, c)) != 0) {
      return std::nullopt;
    }
    const __m512i ab_cd = _mm512_maddubs_epi16(s, merge_ab);        // 16 位：a*64+b、c*64+d
    const __m512i abcd = _mm512_madd_epi16(ab_cd, merge_abcd);      // 32 位：ab*4096+cd
    const __m512i packed = _mm512_permutexvar_epi8(pack, abcd);     // 每组 3 个字节，共 48 个
    _mm512_mask_storeu_epi8(out.data() + i / 4 * 3, low48, packed); // 只写 48 字节
  }
  return base64_finish_scalar(in, i, std::move(out));
}
} // namespace simd::ch14
#endif
