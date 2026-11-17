#if defined(__aarch64__)
#include "kernels.hpp"
#include "02_masks/kernels.hpp"
#include "02_masks/neon_mask.hpp"
#include "04_classification/kernels.hpp"
#include "06_prefix_state/kernels.hpp"
#include <algorithm>
#include <arm_neon.h>
#include <array>
#include <bit>

namespace simd::ch12 {
namespace {
struct Masks {
  std::uint64_t structural;
  std::uint64_t quote;
  std::uint64_t backslash;
};

// 64 字节由四个 16 字节向量组成，比较结果用 movemask64 合成 64 位位图。
Masks classify_neon(const std::uint8_t *p) {
  const uint8x16_t quote = vdupq_n_u8('"');
  const uint8x16_t backslash = vdupq_n_u8('\\');
  const uint8x16_t a = vld1q_u8(p), b = vld1q_u8(p + 16);
  const uint8x16_t c = vld1q_u8(p + 32), d = vld1q_u8(p + 48);
  return {ch04::structural64_neon(p),
          ch02::movemask64(vceqq_u8(a, quote), vceqq_u8(b, quote), vceqq_u8(c, quote),
                           vceqq_u8(d, quote)),
          ch02::movemask64(vceqq_u8(a, backslash), vceqq_u8(b, backslash),
                           vceqq_u8(c, backslash), vceqq_u8(d, backslash))};
}

// 与 x86.cpp 的 block_avx512 相同，只是分类与 prefix XOR 换成 NEON 与 shift-doubling。
template <EscapeFn *escape>
void block_neon(const std::uint8_t *p, unsigned width, std::size_t base, JsonState &state,
                std::vector<std::size_t> &out) {
  const std::uint64_t valid = width >= 64 ? ~std::uint64_t{0} : (std::uint64_t{1} << width) - 1;
  const Masks m = classify_neon(p);
  const std::uint64_t escaped = escape(m.backslash, width, state.odd_backslashes);
  const std::uint64_t unescaped = m.quote & ~escaped & valid;
  const std::uint64_t inside =
      ch06::prefix_xor(unescaped) ^ (state.in_string ? ~std::uint64_t{0} : 0);
  const std::uint64_t positions = m.structural & ~inside & valid;
  const std::size_t k = out.size();
  out.resize(k + static_cast<std::size_t>(std::popcount(positions)));
  ch02::emit_positions(positions, base, out.data() + k);
  state.in_string ^= (std::popcount(unescaped) & 1) != 0;
}

template <EscapeFn *escape>
void scan_neon(Bytes chunk, JsonState &state, std::vector<std::size_t> &out) {
  const std::size_t n = chunk.size();
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    block_neon<escape>(chunk.data() + i, 64, state.offset + i, state, out);
  }
  if (i < n) {
    std::array<std::uint8_t, 64> padded{};
    std::copy_n(chunk.data() + i, n - i, padded.data());
    block_neon<escape>(padded.data(), static_cast<unsigned>(n - i), state.offset + i, state, out);
  }
  state.offset += n;
}
} // namespace

void structural_positions_neon_serial(Bytes chunk, JsonState &state,
                                      std::vector<std::size_t> &out) {
  scan_neon<escaped_serial>(chunk, state, out);
}

void structural_positions_neon(Bytes chunk, JsonState &state, std::vector<std::size_t> &out) {
  scan_neon<escaped_bitpar>(chunk, state, out);
}
} // namespace simd::ch12
#endif
