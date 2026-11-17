#pragma once
// 第 15 章：数字解析与 SWAR。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <cstdint>
#include <optional>
#include <vector>

namespace simd::ch15 {
inline constexpr std::uint64_t kU64Max = UINT64_MAX; // 18446744073709551615，20 位

// ---- 定长解析：p 指向恰好 8（或 16）个 '0'..'9'，由调用者保证 ----
// 只读 p[0..8)（或 p[0..16)）。输入含非数字时结果无意义，但不是未定义行为。
using Parse8Fn = std::uint32_t(const unsigned char *p);
std::uint32_t parse8_scalar(const unsigned char *p); // 乘加树
std::uint32_t parse8_swar(const unsigned char *p);   // 一个 uint64 中的乘加树

using Parse16Fn = std::uint64_t(const unsigned char *p);
std::uint64_t parse16_scalar(const unsigned char *p);
std::uint64_t parse16_swar(const unsigned char *p);
std::uint64_t parse16_ssse3(const unsigned char *p); // pmaddubsw + pmaddwd + packssdw
std::uint64_t parse16_neon(const unsigned char *p);

// ---- SWAR 工具 ----
// 按小端读 8 个字节：p[0] 在最低字节。
std::uint64_t load_u64_le(const unsigned char *p);
// w 是 load_u64_le 读出的原始字节。结果只在各字节的最高位上可能为 1。
// 结果为 0 当且仅当 8 个字节都是 '0'..'9'；不为 0 时，最低置位所在的字节是第一个非数字字节。
std::uint64_t nondigit_bits_swar(std::uint64_t w);
bool all_digits8_swar(const unsigned char *p);

inline std::vector<Impl<Parse8Fn>> parse8_impls() {
  // SWAR 只用标准 C++ 的 64 位整数运算，任何平台都可加入。
  return {{"scalar", parse8_scalar}, {"swar", parse8_swar}};
}

inline std::vector<Impl<Parse16Fn>> parse16_impls() {
  std::vector<Impl<Parse16Fn>> v{{"scalar", parse16_scalar}, {"swar", parse16_swar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  // SSSE3 不是 x86-64 基线，需要运行时检测。
  if (cpu::ssse3()) {
    v.push_back({"ssse3", parse16_ssse3});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", parse16_neon});
#endif
  return v;
}

// ---- 变长 uint64：整个 in 必须是非空的十进制数字串 ----
// 允许前导零；空串、任何非 '0'..'9' 字节（包括 '+'、'-'）、值超过 kU64Max 都返回 nullopt。
using ParseU64Fn = std::optional<std::uint64_t>(Bytes in);
std::optional<std::uint64_t> parse_u64_scalar(Bytes in); // 逐位，先检查溢出再乘 10
std::optional<std::uint64_t> parse_u64_fast(Bytes in);   // 每 8 位一组 SWAR，基数 10^8

inline std::vector<Impl<ParseU64Fn>> parse_u64_impls() {
  return {{"scalar", parse_u64_scalar}, {"fast", parse_u64_fast}};
}

// ---- 练习 ----
// parse_u64_stop（推荐）：从 in 开头读最长的数字前缀，遇到第一个非数字字节停止。
//   none：    value 为前缀的值，consumed 为前缀长度（>= 1）。
//   empty：   in 为空，value = 0，consumed = 0。
//   invalid： in[0] 不是数字，value = 0，consumed = 0。
//   overflow：前缀的值超过 kU64Max，value = 0，consumed 仍为整个数字前缀的长度。
// 与 std::from_chars 对无符号十进制的约定一致。
enum class ParseError { none, empty, invalid, overflow };
struct Parsed {
  std::uint64_t value;
  std::size_t consumed;
  ParseError error;
  bool operator==(const Parsed &) const = default;
};
using ParseStopFn = Parsed(Bytes in);
Parsed parse_u64_stop_scalar(Bytes in);
Parsed parse_u64_stop_fast(Bytes in);

inline std::vector<Impl<ParseStopFn>> parse_u64_stop_impls() {
  return {{"scalar", parse_u64_stop_scalar}, {"fast", parse_u64_stop_fast}};
}

// parse8_batch（实践）：p 指向 64 个 '0'..'9'，out[k] = p[8k..8k+8) 的值。
using Batch8 = std::array<std::uint32_t, 8>;
using Parse8BatchFn = Batch8(const unsigned char *p);
Batch8 parse8_batch_scalar(const unsigned char *p);
Batch8 parse8_batch_avx512(const unsigned char *p);
Batch8 parse8_batch_neon(const unsigned char *p);

inline std::vector<Impl<Parse8BatchFn>> parse8_batch_impls() {
  std::vector<Impl<Parse8BatchFn>> v{{"scalar", parse8_batch_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", parse8_batch_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", parse8_batch_neon});
#endif
  return v;
}
} // namespace simd::ch15
