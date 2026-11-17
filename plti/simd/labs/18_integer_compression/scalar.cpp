#include "kernels.hpp"
#include <algorithm>

namespace simd::ch18 {
Encoded encode(std::span<const std::uint32_t> in) {
  Encoded out{in.size(), {}, {}};
  out.controls.reserve((in.size() + 3) / 4);
  out.data.reserve(in.size() * 4);
  for (std::size_t g = 0; g < in.size(); g += 4) {
    unsigned control = 0;
    for (unsigned j = 0; j < 4 && g + j < in.size(); ++j) {
      const std::uint32_t v = in[g + j];
      const unsigned len = byte_length(v);
      control |= (len - 1) << (2 * j);
      for (unsigned b = 0; b < len; ++b) {
        out.data.push_back(static_cast<std::uint8_t>(v >> (8 * b))); // 小端：低字节在前
      }
    }
    out.controls.push_back(static_cast<std::uint8_t>(control)); // 末组多余字段保持 0
  }
  return out;
}

namespace {
std::uint32_t load_le(const std::uint8_t *p, unsigned len) {
  std::uint32_t v = 0;
  for (unsigned b = 0; b < len; ++b) {
    v |= static_cast<std::uint32_t>(p[b]) << (8 * b);
  }
  return v;
}
} // namespace

std::optional<std::array<std::uint32_t, 4>> decode4_scalar(std::uint8_t control, Bytes data) {
  if (data.size() < length_table[control]) {
    return std::nullopt;
  }
  std::array<std::uint32_t, 4> out{};
  std::size_t offset = 0;
  for (unsigned j = 0; j < 4; ++j) {
    const unsigned len = field_length(control, j);
    out[j] = load_le(data.data() + offset, len);
    offset += len;
  }
  return out;
}

bool decode_from_scalar(EncodedView in, std::size_t group, std::size_t offset,
                        std::span<std::uint32_t> out) {
  const std::size_t groups = (in.count + 3) / 4;
  for (std::size_t g = group; g < groups; ++g) {
    const unsigned control = in.controls[g];
    // 末组只解 count 决定的有效个数，多余字段不消耗数据。
    const std::size_t k = std::min<std::size_t>(4, in.count - 4 * g);
    for (unsigned j = 0; j < k; ++j) {
      const unsigned len = field_length(control, j);
      if (in.data.size() - offset < len) { // 不变量 offset <= data.size()，减法不回绕
        return false;
      }
      out[4 * g + j] = load_le(in.data.data() + offset, len);
      offset += len;
    }
  }
  return true;
}

bool decode_scalar(EncodedView in, std::span<std::uint32_t> out) {
  return decode_fits(in, out) && decode_from_scalar(in, 0, 0, out);
}
} // namespace simd::ch18
