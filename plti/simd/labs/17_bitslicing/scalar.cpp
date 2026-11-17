#include "kernels.hpp"
#include <algorithm>
#include <cstring>

namespace simd::ch17 {
Byte8 transpose8x8_scalar(Byte8 in) {
  Byte8 out{};
  for (unsigned i = 0; i < 8; ++i) {
    for (unsigned k = 0; k < 8; ++k) {
      out[k] = static_cast<std::uint8_t>(out[k] | (((in[i] >> k) & 1u) << i));
    }
  }
  return out;
}

// 把 x 中 mask 选中的位与它们左边 shift 位处的位互换。要求 mask 与 mask << shift 不相交。
constexpr std::uint64_t delta_swap(std::uint64_t x, std::uint64_t mask, unsigned shift) {
  const std::uint64_t t = (x ^ (x >> shift)) & mask;
  return x ^ t ^ (t << shift);
}

// 小端下 bit 8i + k 是第 i 行第 k 列，转置把它换到 bit 8k + i。
std::uint64_t transpose8x8_u64(std::uint64_t x) {
  x = delta_swap(x, 0x00AA00AA00AA00AA, 7);  // 2x2 子块内：(i, k) <-> (i + 1, k - 1)
  x = delta_swap(x, 0x0000CCCC0000CCCC, 14); // 4x4 子块内的 2x2 子块：(i, k) <-> (i + 2, k - 2)
  x = delta_swap(x, 0x00000000F0F0F0F0, 28); // 两个 4x4 子块：(i, k) <-> (i + 4, k - 4)
  return x;
}

Byte8 transpose8x8_swar(Byte8 in) {
  return std::bit_cast<Byte8>(transpose8x8_u64(std::bit_cast<std::uint64_t>(in)));
}

Planes bitplanes64_scalar(const std::uint8_t *p) {
  Planes planes{};
  for (unsigned i = 0; i < 64; ++i) {
    for (unsigned k = 0; k < 8; ++k) {
      planes[k] |= std::uint64_t{(p[i] >> k) & 1u} << i;
    }
  }
  return planes;
}

Planes bitplanes64_swar(const std::uint8_t *p) {
  Planes planes{};
  for (unsigned q = 0; q < 8; ++q) {
    std::uint64_t x;
    std::memcpy(&x, p + 8 * q, 8);
    // 转置后字节 k 是平面 k 在位置 8q..8q+7 上的 8 位，放到平面 k 的 bit 8q..8q+7。
    const std::uint64_t t = transpose8x8_u64(x);
    for (unsigned k = 0; k < 8; ++k) {
      planes[k] |= ((t >> (8 * k)) & 0xFF) << (8 * q);
    }
  }
  return planes;
}

void from_bitplanes64_scalar(const Planes &planes, std::uint8_t *out) {
  for (unsigned i = 0; i < 64; ++i) {
    unsigned x = 0;
    for (unsigned k = 0; k < 8; ++k) {
      x |= static_cast<unsigned>((planes[k] >> i) & 1) << k;
    }
    out[i] = static_cast<std::uint8_t>(x);
  }
}

Planes load_planes(const std::uint8_t *p, std::size_t n, PlanesFn *to_planes) {
  if (n >= 64) {
    return to_planes(p);
  }
  std::array<std::uint8_t, 64> buf{}; // 填充字节为 0x00
  std::copy_n(p, n, buf.begin());
  return to_planes(buf.data());
}

std::uint64_t eq_const_planes(const Planes &b, std::uint8_t c) {
  std::uint64_t m = ~std::uint64_t{0};
  for (unsigned k = 0; k < 8; ++k) {
    m &= ((c >> k) & 1u) ? b[k] : ~b[k];
  }
  return m;
}

std::uint64_t is_digit_planes(const Planes &b) {
  // 高 nibble 为 0011。
  const std::uint64_t hi3 = ~(b[7] | b[6]) & b[5] & b[4];
  // 低 nibble <= 9：0..7 的 bit 3 为 0，8 与 9 的 bit 3 为 1 且 bit 2、bit 1 为 0。
  const std::uint64_t le9 = ~(b[3] & (b[2] | b[1]));
  return hi3 & le9;
}

Classes ascii_classes_planes(const Planes &b) {
  const std::uint64_t le9 = ~(b[3] & (b[2] | b[1]));
  const std::uint64_t digit = ~(b[7] | b[6]) & b[5] & b[4] & le9;
  // 大小写字母只差 bit 5：高 nibble 4 / 6 配低 nibble 1..F，5 / 7 配 0..A。
  const std::uint64_t nonzero = b[3] | b[2] | b[1] | b[0];
  const std::uint64_t le10 = ~(b[3] & (b[2] | (b[1] & b[0])));
  const std::uint64_t letter = ~b[7] & b[6] & ((~b[4] & nonzero) | (b[4] & le10));
  return {digit, letter & ~b[5], letter & b[5]};
}

void eq_const_bitmap(Bytes in, std::uint8_t c, std::span<std::uint64_t> out, PlanesFn *to_planes) {
  for (std::size_t i = 0, w = 0; i < in.size(); i += 64, ++w) {
    const std::size_t n = std::min<std::size_t>(64, in.size() - i);
    const Planes planes = load_planes(in.data() + i, n, to_planes);
    // c 的某一位为 0 时公式取 ~B[k]，填充位置在那里是 1，所以必须与 valid_mask 相与。
    out[w] = eq_const_planes(planes, c) & valid_mask(n);
  }
}
} // namespace simd::ch17
