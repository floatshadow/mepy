#include "kernels.hpp"

namespace simd::ch13 {
LeadRule lead_rule(std::uint8_t b) {
  if (b < 0x80) {
    return {1, 0, 0}; // ASCII
  }
  if (b < 0xC2) {
    return {0, 0, 0}; // 80..BF 是 continuation；C0、C1 只能写出过长编码
  }
  if (b < 0xE0) {
    return {2, 0x80, 0xBF};
  }
  if (b == 0xE0) {
    return {3, 0xA0, 0xBF}; // E0 80..9F 是 U+0000..U+07FF 的过长编码
  }
  if (b == 0xED) {
    return {3, 0x80, 0x9F}; // ED A0..BF 是代理项 U+D800..U+DFFF
  }
  if (b < 0xF0) {
    return {3, 0x80, 0xBF};
  }
  if (b == 0xF0) {
    return {4, 0x90, 0xBF}; // F0 80..8F 是 U+0000..U+FFFF 的过长编码
  }
  if (b < 0xF4) {
    return {4, 0x80, 0xBF};
  }
  if (b == 0xF4) {
    return {4, 0x80, 0x8F}; // F4 90..BF 超过 U+10FFFF
  }
  return {0, 0, 0}; // F5..FF 只能写出超过 U+10FFFF 的值
}

bool validate_scalar(Bytes in) {
  const std::size_t n = in.size();
  std::size_t i = 0;
  while (i < n) {
    const LeadRule r = lead_rule(in[i]);
    if (r.length == 0 || n - i < r.length) {
      return false; // 非法首字节，或 EOF 截断
    }
    if (r.length >= 2 && (in[i + 1] < r.lo || in[i + 1] > r.hi)) {
      return false;
    }
    for (unsigned k = 2; k < r.length; ++k) {
      if ((in[i + k] & 0xC0) != 0x80) {
        return false;
      }
    }
    i += r.length;
  }
  return true;
}
} // namespace simd::ch13
