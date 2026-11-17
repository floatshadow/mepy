// SWAR 实现：只用 64 位整数运算，任何平台都编译。
#include "kernels.hpp"
#include <bit>
#include <cstring>

namespace simd::ch15 {
static_assert(std::endian::native == std::endian::little, "SWAR 布局假定小端：p[0] 在最低字节");

std::uint64_t load_u64_le(const unsigned char *p) {
  std::uint64_t w;
  std::memcpy(&w, p, 8); // 不要求对齐，编译为一条 8 字节 load
  return w;
}

std::uint64_t nondigit_bits_swar(std::uint64_t w) {
  // 字节 x < '0' 时 x - 0x30 借位到最高位，x > '9' 时 x + 0x46 进位到最高位（x <= 0xB9），
  // x >= 0xBA 时 x - 0x30 >= 0x8A。最低的非法字节以下没有进位和借位，所以它一定被标出。
  const std::uint64_t over = w + 0x4646464646464646u;
  const std::uint64_t under = w - 0x3030303030303030u;
  return (over | under) & 0x8080808080808080u;
}

bool all_digits8_swar(const unsigned char *p) { return nondigit_bits_swar(load_u64_le(p)) == 0; }

namespace {
std::uint32_t parse8_word(std::uint64_t w) {
  std::uint64_t v = w - 0x3030303030303030u; // 字节 k = d_k，d_0 是最高位数字
  // 每层：v * (1 + (B << s)) 让字段 k+1 加上 B 倍的字段 k，>> s 把它移到字段 k，
  // mask 只留偶数号字段。各字段的和不超过字段宽度，所以没有进位跨字段。
  v = ((v * (1 + (10u << 8))) >> 8) & 0x00FF00FF00FF00FFu;              // 16 位字段：0..99
  v = ((v * (1 + (100u << 16))) >> 16) & 0x0000FFFF0000FFFFu;           // 32 位字段：0..9999
  return static_cast<std::uint32_t>((v * (1 + (10000ull << 32))) >> 32); // 0..99999999
}
} // namespace

std::uint32_t parse8_swar(const unsigned char *p) { return parse8_word(load_u64_le(p)); }

std::uint64_t parse16_swar(const unsigned char *p) {
  return std::uint64_t{parse8_swar(p)} * 100000000u + parse8_swar(p + 8);
}

std::optional<std::uint64_t> parse_u64_fast(Bytes in) {
  constexpr std::uint64_t kBase = 100000000; // 10^8
  const std::size_t n = in.size();
  if (n == 0) {
    return std::nullopt;
  }
  std::uint64_t v = 0;
  std::size_t i = 0;
  for (; n - i >= 8; i += 8) {
    const std::uint64_t w = load_u64_le(in.data() + i);
    if (nondigit_bits_swar(w) != 0) {
      return std::nullopt;
    }
    const std::uint32_t chunk = parse8_word(w);
    // 与逐位版本同理，基数换成 10^8：MAX / 10^8 = 184467440737，MAX % 10^8 = 9551615。
    if (v > kU64Max / kBase || (v == kU64Max / kBase && chunk > kU64Max % kBase)) {
      return std::nullopt;
    }
    v = v * kBase + chunk;
  }
  for (; i < n; ++i) { // 不足 8 位的尾部逐位处理
    const unsigned d = static_cast<std::uint8_t>(in[i] - '0');
    if (d > 9) {
      return std::nullopt;
    }
    if (v > kU64Max / 10 || (v == kU64Max / 10 && d > kU64Max % 10)) {
      return std::nullopt;
    }
    v = 10 * v + d;
  }
  return v;
}
} // namespace simd::ch15
