#include "kernels.hpp"

namespace simd::ch14 {
std::uint8_t hex_value(std::uint8_t c) {
  const auto digit = static_cast<std::uint8_t>(c - '0');
  if (digit <= 9) {
    return digit;
  }
  // | 0x20 把 'A'..'F' 变成 'a'..'f'；只有这 12 个字节在 | 0x20 之后落进 'a'..'f'。
  const auto letter = static_cast<std::uint8_t>((c | 0x20) - 'a');
  if (letter <= 5) {
    return static_cast<std::uint8_t>(letter + 10);
  }
  return 0xFF;
}

bool hex_decode_into_scalar(Bytes in, std::uint8_t *out) {
  for (std::size_t i = 0; i < in.size(); i += 2) {
    const std::uint8_t hi = hex_value(in[i]);
    const std::uint8_t lo = hex_value(in[i + 1]);
    if ((hi | lo) & 0xF0) {
      return false;
    }
    *out++ = static_cast<std::uint8_t>(hi << 4 | lo);
  }
  return true;
}

Decoded decode_hex_scalar(Bytes in) {
  if (in.size() % 2 != 0) {
    return std::nullopt;
  }
  std::vector<std::uint8_t> out(in.size() / 2);
  if (!hex_decode_into_scalar(in, out.data())) {
    return std::nullopt;
  }
  return out;
}

namespace {
std::uint8_t base64_value(std::uint8_t c) { return c < 128 ? kBase64Table[c] : 0x80; }

// 不含 padding 的完整组：每 4 个字符写 3 个字节。
bool base64_groups_scalar(Bytes in, std::uint8_t *out) {
  for (std::size_t i = 0; i < in.size(); i += 4, out += 3) {
    const std::uint8_t a = base64_value(in[i]), b = base64_value(in[i + 1]);
    const std::uint8_t c = base64_value(in[i + 2]), d = base64_value(in[i + 3]);
    if ((a | b | c | d) & 0x80) {
      return false;
    }
    out[0] = static_cast<std::uint8_t>(a << 2 | b >> 4);
    out[1] = static_cast<std::uint8_t>(b << 4 | c >> 2);
    out[2] = static_cast<std::uint8_t>(c << 6 | d);
  }
  return true;
}

// 末组恰好 4 个字符。返回写出的字节数 1..3，非法时返回 -1。
int base64_last_scalar(Bytes g, std::uint8_t *out) {
  const std::uint8_t a = base64_value(g[0]), b = base64_value(g[1]);
  if ((a | b) & 0x80) {
    return -1;
  }
  out[0] = static_cast<std::uint8_t>(a << 2 | b >> 4);
  if (g[2] == '=') {
    // xx==：b 的低 4 位没有落进任何输出字节，canonical 编码要求它们为零。
    return g[3] == '=' && (b & 0x0F) == 0 ? 1 : -1;
  }
  const std::uint8_t c = base64_value(g[2]);
  if (c & 0x80) {
    return -1;
  }
  out[1] = static_cast<std::uint8_t>(b << 4 | c >> 2);
  if (g[3] == '=') {
    return (c & 0x03) == 0 ? 2 : -1; // xxx=：c 的低 2 位同理
  }
  const std::uint8_t d = base64_value(g[3]);
  if (d & 0x80) {
    return -1;
  }
  out[2] = static_cast<std::uint8_t>(c << 6 | d);
  return 3;
}
} // namespace

Decoded base64_finish_scalar(Bytes in, std::size_t i, std::vector<std::uint8_t> out) {
  if (in.empty()) {
    return out;
  }
  const std::size_t last = in.size() - 4; // 末组起点
  if (!base64_groups_scalar(in.subspan(i, last - i), out.data() + i / 4 * 3)) {
    return std::nullopt;
  }
  const int k = base64_last_scalar(in.subspan(last), out.data() + last / 4 * 3);
  if (k < 0) {
    return std::nullopt;
  }
  out.resize(last / 4 * 3 + static_cast<std::size_t>(k));
  return out;
}

Decoded decode_base64_scalar(Bytes in) {
  if (in.size() % 4 != 0) {
    return std::nullopt;
  }
  return base64_finish_scalar(in, 0, std::vector<std::uint8_t>(in.size() / 4 * 3));
}
} // namespace simd::ch14
