#if defined(__x86_64__)
#include "kernels.hpp"
#include <immintrin.h>

namespace simd::ch02 {
namespace {
// x 中等于 c[0..3] 任一字节的 lane 在结果中置 1。
__attribute__((target("avx512f,avx512bw"))) inline __mmask64 match4(__m512i x, const __m512i *c) {
  const __mmask64 k01 =
      _kor_mask64(_mm512_cmpeq_epi8_mask(x, c[0]), _mm512_cmpeq_epi8_mask(x, c[1]));
  const __mmask64 k23 =
      _kor_mask64(_mm512_cmpeq_epi8_mask(x, c[2]), _mm512_cmpeq_epi8_mask(x, c[3]));
  return _kor_mask64(k01, k23);
}
} // namespace

__attribute__((target("avx512f,avx512bw"))) std::size_t find_first_of_avx512(Bytes input,
                                                                             Bytes needles) {
  const std::size_t n = input.size();
  if (needles.empty()) {
    return n;
  }
  __m512i c[4];
  for (std::size_t j = 0; j < 4; ++j) {
    c[j] = _mm512_set1_epi8(static_cast<char>(padded_needle(needles, j)));
  }
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    const std::uint64_t m = _cvtmask64_u64(match4(_mm512_loadu_si512(input.data() + i), c));
    if (m != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(m));
    }
  }
  return i + find_first_of_scalar(input.subspan(i), needles);
}

__attribute__((target("avx512f,avx512bw"))) std::size_t find_first_of_avx512_probe(Bytes input,
                                                                                   Bytes needles) {
  const std::size_t n = input.size();
  if (needles.empty()) {
    return n;
  }
  __m512i c[4];
  for (std::size_t j = 0; j < 4; ++j) {
    c[j] = _mm512_set1_epi8(static_cast<char>(padded_needle(needles, j)));
  }
  const std::uint8_t *p = input.data();
  std::size_t i = 0;
  for (; n - i >= 256; i += 256) {
    const __mmask64 k0 = match4(_mm512_loadu_si512(p + i), c);
    const __mmask64 k1 = match4(_mm512_loadu_si512(p + i + 64), c);
    const __mmask64 k2 = match4(_mm512_loadu_si512(p + i + 128), c);
    const __mmask64 k3 = match4(_mm512_loadu_si512(p + i + 192), c);
    // 四块合并成一次存在性测试。kortest 直接在 mask 寄存器上设置标志位。
    if (_kortestz_mask64_u8(_kor_mask64(k0, k1), _kor_mask64(k2, k3))) {
      continue;
    }
    // 至少一块非零，下面的循环一定返回。
    const std::uint64_t m[4] = {_cvtmask64_u64(k0), _cvtmask64_u64(k1), _cvtmask64_u64(k2),
                                _cvtmask64_u64(k3)};
    for (std::size_t b = 0; b < 4; ++b) {
      if (m[b] != 0) {
        return i + 64 * b + static_cast<std::size_t>(std::countr_zero(m[b]));
      }
    }
  }
  // 不足 4 块的部分按 find_first_of_avx512 的方式逐块处理。
  for (; n - i >= 64; i += 64) {
    const std::uint64_t m = _cvtmask64_u64(match4(_mm512_loadu_si512(p + i), c));
    if (m != 0) {
      return i + static_cast<std::size_t>(std::countr_zero(m));
    }
  }
  return i + find_first_of_scalar(input.subspan(i), needles);
}
} // namespace simd::ch02
#endif
