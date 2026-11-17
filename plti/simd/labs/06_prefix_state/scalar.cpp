#include "kernels.hpp"
#include <algorithm>
#include <bit>

namespace simd::ch06 {
std::uint32_t delta_decode_scalar(std::span<const std::uint32_t> in,
                                  std::span<std::uint32_t> out, std::uint32_t carry) {
  for (std::size_t i = 0; i < in.size(); ++i) {
    carry += in[i]; // uint32_t 加法按模 2^32 回绕
    out[i] = carry;
  }
  return carry;
}

std::uint64_t prefix_xor_serial(std::uint64_t q) {
  std::uint64_t out = 0, state = 0;
  for (unsigned i = 0; i < 64; ++i) {
    state ^= (q >> i) & 1;
    out |= state << i;
  }
  return out;
}

std::uint64_t prefix_xor(std::uint64_t q) {
  // 不变量：以 s 为移位量的一步之后，bit i 是 q 在 [i - 2s + 1, i] 内各位的 XOR。
  q ^= q << 1;
  q ^= q << 2;
  q ^= q << 4;
  q ^= q << 8;
  q ^= q << 16;
  q ^= q << 32;
  return q;
}

Prefix prefix_xor_block(std::uint64_t bits, unsigned width, bool carry) {
  // width == 64 时 1 << 64 是未定义行为，单独处理。
  const std::uint64_t valid = width >= 64 ? ~std::uint64_t{0} : (std::uint64_t{1} << width) - 1;
  const std::uint64_t q = bits & valid;
  const std::uint64_t enter = carry ? ~std::uint64_t{0} : 0;
  // prefix_xor(q) 在 width 以上的位等于整块奇偶性，必须清掉。
  const std::uint64_t states = (prefix_xor(q) ^ enter) & valid;
  return {states, carry != ((std::popcount(q) & 1) != 0)};
}

Summary combine(Summary a, Summary b) {
  return {a.delta + b.delta, std::min(a.min_prefix, a.delta + b.min_prefix)};
}

Summary summarize(Bytes in) {
  Summary s = identity_summary;
  for (const std::uint8_t c : in) {
    s.delta += c == '(' ? 1 : c == ')' ? -1 : 0;
    s.min_prefix = std::min(s.min_prefix, s.delta);
  }
  return s;
}

bool balanced(Summary s, int entry_depth) {
  return entry_depth + s.min_prefix >= 0 && entry_depth + s.delta == 0;
}
} // namespace simd::ch06
