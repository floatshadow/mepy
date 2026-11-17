#pragma once
// 第 14 章：Hex 与 Base64。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <cstdint>
#include <optional>
#include <vector>

namespace simd::ch14 {
using Decoded = std::optional<std::vector<std::uint8_t>>;

// ---- Hex 解码 ----
// 每两个字符解码为一个字节，前一个字符是高 nibble。'0'..'9'、'a'..'f'、'A'..'F' 均接受。
// 奇数长度或含其他字节时返回 nullopt；空输入得到空向量。
using DecodeFn = Decoded(Bytes in);
Decoded decode_hex_scalar(Bytes in);
Decoded decode_hex_avx512(Bytes in);
Decoded decode_hex_neon(Bytes in);

// 返回 c 表示的 0..15；非法字符返回 0xFF。
std::uint8_t hex_value(std::uint8_t c);
// 标量尾部：要求 in.size() 为偶数，写 in.size() / 2 字节到 out。有非法字符时返回 false。
bool hex_decode_into_scalar(Bytes in, std::uint8_t *out);

inline std::vector<Impl<DecodeFn>> decode_hex_impls() {
  std::vector<Impl<DecodeFn>> v{{"scalar", decode_hex_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", decode_hex_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", decode_hex_neon});
#endif
  return v;
}

// ---- 严格 Base64 解码（RFC 4648 标准字母表 A-Z a-z 0-9 + /）----
// 不接受空白；长度必须是 4 的倍数；'=' 只能出现在末组，形如 xx== 或 xxx=；
// 要求 canonical pad bits：xx== 中第二个 sextet 的低 4 位为零，xxx= 中第三个 sextet 的低 2 位为零。
// 违反任一条返回 nullopt；空输入得到空向量。
Decoded decode_base64_scalar(Bytes in);
Decoded decode_base64_avx512(Bytes in); // 需要 AVX-512VBMI
Decoded decode_base64_neon(Bytes in);

// ASCII 到 sextet 的 128 项表。非法字符（包括 '='）映射为 0x80，>= 0x80 的字节由调用者另行拒绝。
inline constexpr std::array<std::uint8_t, 128> kBase64Table = [] {
  std::array<std::uint8_t, 128> t{};
  t.fill(0x80);
  constexpr char alphabet[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  for (std::uint8_t v = 0; v < 64; ++v) {
    t[static_cast<std::uint8_t>(alphabet[v])] = v;
  }
  return t;
}();

// 标量收尾：in 满足长度契约，out.size() == in.size() / 4 * 3，前 i 个字符（i 是 4 的倍数，
// 且不超过末组起点）已由调用者解码。解码其余不含 padding 的组与末组，并把 out 截到实际长度。
Decoded base64_finish_scalar(Bytes in, std::size_t i, std::vector<std::uint8_t> out);

inline std::vector<Impl<DecodeFn>> decode_base64_impls() {
  std::vector<Impl<DecodeFn>> v{{"scalar", decode_base64_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512vbmi()) {
    v.push_back({"avx512vbmi", decode_base64_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", decode_base64_neon});
#endif
  return v;
}

// ---- 练习 ----
// encode_hex（推荐）：每个字节写成两个小写 hex 字符，高 nibble 在前。
// 要求 out.size() >= 2 * in.size()，只写 out 的前 2 * in.size() 个字节。
using EncodeHexFn = void(Bytes in, MutableBytes out);
void encode_hex_scalar(Bytes in, MutableBytes out);
void encode_hex_avx512(Bytes in, MutableBytes out);
void encode_hex_neon(Bytes in, MutableBytes out);

inline std::vector<Impl<EncodeHexFn>> encode_hex_impls() {
  std::vector<Impl<EncodeHexFn>> v{{"scalar", encode_hex_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", encode_hex_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", encode_hex_neon});
#endif
  return v;
}

// base64_skip_whitespace（实践）：先删去空格、'\t'、'\n'、'\r'，再按严格契约解码。
// 其余字节（包括 '=' 的位置规则）的处理与 decode_base64_scalar 相同。
Decoded decode_base64_skip_whitespace(Bytes in);
} // namespace simd::ch14
