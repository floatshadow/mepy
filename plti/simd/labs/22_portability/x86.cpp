#if defined(__x86_64__)
#include "kernels.hpp"
#include <bit>
#include <cstring>
#include <immintrin.h>

namespace simd::ch22 {
__attribute__((target("avx512f,avx512bw"))) std::size_t
count_equal_tail_buffer_avx512(const std::uint8_t *p, std::size_t n, std::uint8_t value) {
  const __m512i needle = _mm512_set1_epi8(static_cast<char>(value));
  std::size_t count = 0, i = 0;
  for (; n - i >= 64; i += 64) {
    const __mmask64 eq = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p + i), needle);
    count += static_cast<std::size_t>(std::popcount(_cvtmask64_u64(eq)));
  }
  const std::size_t r = n - i; // 0..63
  if (r != 0) {
    // 缓冲全部初始化为 0，只把 r 个有效字节复制进来，读缓冲不会越过输入。
    alignas(64) std::uint8_t buf[64] = {};
    std::memcpy(buf, p + i, r);
    const __mmask64 eq = _mm512_cmpeq_epi8_mask(_mm512_load_si512(buf), needle);
    // 填充字节同样参与比较。value == 0 时它们全部命中，valid 只保留前 r 个 lane。
    const std::uint64_t valid = (std::uint64_t{1} << r) - 1;
    count += static_cast<std::size_t>(std::popcount(valid & _cvtmask64_u64(eq)));
  }
  return count;
}

__attribute__((target("avx512f,avx512bw"))) std::size_t
count_equal_tail_masked_avx512(const std::uint8_t *p, std::size_t n, std::uint8_t value) {
  const __m512i needle = _mm512_set1_epi8(static_cast<char>(value));
  std::size_t count = 0, i = 0;
  for (; n - i >= 64; i += 64) {
    const __mmask64 eq = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p + i), needle);
    count += static_cast<std::size_t>(std::popcount(_cvtmask64_u64(eq)));
  }
  const std::size_t r = n - i; // 0..63
  if (r != 0) {
    const __mmask64 valid = _cvtu64_mask64((std::uint64_t{1} << r) - 1);
    // 只访问 valid 为 1 的字节。其余 lane 不读内存、不产生异常，在 x 中为 0。
    const __m512i x = _mm512_maskz_loadu_epi8(valid, p + i);
    // 比较也带 valid：value == 0 时，被置零的 lane 不能算作命中。
    const __mmask64 eq = _mm512_mask_cmpeq_epi8_mask(valid, x, needle);
    count += static_cast<std::size_t>(std::popcount(_cvtmask64_u64(eq)));
  }
  return count;
}
} // namespace simd::ch22
#endif
