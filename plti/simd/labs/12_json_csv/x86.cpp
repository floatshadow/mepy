#if defined(__x86_64__)
#include "kernels.hpp"
#include "02_masks/kernels.hpp"
#include "04_classification/kernels.hpp"
#include "06_prefix_state/kernels.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <immintrin.h>

namespace simd::ch12 {
namespace {
// 一块 64 字节的三张位图：P（结构标点）、Q（引号）、B（反斜杠）。
struct Masks {
  std::uint64_t structural;
  std::uint64_t quote;
  std::uint64_t backslash;
};

__attribute__((target("avx512f,avx512bw"))) Masks classify_avx512(const std::uint8_t *p) {
  const __m512i x = _mm512_loadu_si512(p);
  return {ch04::structural64_avx512(p), _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('"')),
          _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8('\\'))};
}

// 处理 p[0..63] 中的前 width 个字节，base 是 p[0] 的绝对位置。调用者保证 64 个字节可读，
// 且 width 以上的字节不是引号、反斜杠或结构标点。
template <EscapeFn *escape>
__attribute__((target("avx512f,avx512bw,pclmul"))) void
block_avx512(const std::uint8_t *p, unsigned width, std::size_t base, JsonState &state,
             std::vector<std::size_t> &out) {
  const std::uint64_t valid = width >= 64 ? ~std::uint64_t{0} : (std::uint64_t{1} << width) - 1;
  const Masks m = classify_avx512(p);
  const std::uint64_t escaped = escape(m.backslash, width, state.odd_backslashes);
  const std::uint64_t unescaped = m.quote & ~escaped & valid; // U
  // inclusive：开引号处为 1，闭引号处为 0。标点不是引号，取值与它前后的状态相同。
  const std::uint64_t inside =
      ch06::prefix_xor_clmul(unescaped) ^ (state.in_string ? ~std::uint64_t{0} : 0);
  const std::uint64_t positions = m.structural & ~inside & valid;
  const std::size_t k = out.size();
  out.resize(k + static_cast<std::size_t>(std::popcount(positions)));
  ch02::emit_positions(positions, base, out.data() + k);
  state.in_string ^= (std::popcount(unescaped) & 1) != 0;
}

template <EscapeFn *escape>
__attribute__((target("avx512f,avx512bw,pclmul"))) void
scan_avx512(Bytes chunk, JsonState &state, std::vector<std::size_t> &out) {
  const std::size_t n = chunk.size();
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    block_avx512<escape>(chunk.data() + i, 64, state.offset + i, state, out);
  }
  if (i < n) {
    // 尾部复制到填零的局部块。0x00 不是引号、反斜杠或标点，不会改变任何位图。
    std::array<std::uint8_t, 64> padded{};
    std::copy_n(chunk.data() + i, n - i, padded.data());
    block_avx512<escape>(padded.data(), static_cast<unsigned>(n - i), state.offset + i, state,
                         out);
  }
  state.offset += n;
}
} // namespace

void structural_positions_avx512_serial(Bytes chunk, JsonState &state,
                                        std::vector<std::size_t> &out) {
  scan_avx512<escaped_serial>(chunk, state, out);
}

void structural_positions_avx512(Bytes chunk, JsonState &state, std::vector<std::size_t> &out) {
  scan_avx512<escaped_bitpar>(chunk, state, out);
}
} // namespace simd::ch12
#endif
