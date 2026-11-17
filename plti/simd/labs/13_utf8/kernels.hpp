#pragma once
// 第 13 章：UTF-8 验证。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace simd::ch13 {
// ---- 合法字节规则（Unicode 标准第 3 章表 3-7）----
// length 是以 b 开头的字符的总字节数，0 表示 b 不能开始一个字符
// （continuation byte 80..BF，以及 C0、C1、F5..FF）。
// lo..hi 是第二字节的允许范围，只在 length >= 2 时有意义；第三、第四字节总是 80..BF。
struct LeadRule {
  unsigned length;
  std::uint8_t lo, hi;
};
LeadRule lead_rule(std::uint8_t b);

// ---- 验证：in 是合法 UTF-8 时返回 true ----
// 合法指 in 能完整切分为表 3-7 中的字节序列。空输入合法，以未完成序列结尾不合法。
// 只读 in 范围内的字节。
using ValidateFn = bool(Bytes in);
bool validate_scalar(Bytes in);
bool validate_avx512(Bytes in); // Keiser–Lemire lookup 算法，64 字节一块
bool validate_neon(Bytes in);   // 同一算法，16 字节一块

inline std::vector<Impl<ValidateFn>> validate_impls() {
  std::vector<Impl<ValidateFn>> v{{"scalar", validate_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", validate_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", validate_neon});
#endif
  return v;
}

// ---- 三张 nibble 表的错误标签 ----
// 每个标签描述相邻两字节 (prev1, cur) 的一类错误。bit 6 被两个标签共用：
// 它们的另外两个坐标相同，只在 prev1 的低 nibble 上不同，合并后不产生交叉点。
inline constexpr std::uint8_t TOO_SHORT = 1 << 0;      // 11______ 0_______ 或 11______ 11______
inline constexpr std::uint8_t TOO_LONG = 1 << 1;       // 0_______ 10______
inline constexpr std::uint8_t OVERLONG_3 = 1 << 2;     // 11100000 100_____
inline constexpr std::uint8_t TOO_LARGE = 1 << 3;      // 11110100 1001____ 等，见正文
inline constexpr std::uint8_t SURROGATE = 1 << 4;      // 11101101 101_____
inline constexpr std::uint8_t OVERLONG_2 = 1 << 5;     // 1100000_ 10______
inline constexpr std::uint8_t TOO_LARGE_1000 = 1 << 6; // 11110101..11111111 1000____
inline constexpr std::uint8_t OVERLONG_4 = 1 << 6;     // 11110000 1000____
inline constexpr std::uint8_t TWO_CONTS = 1 << 7;      // 10______ 10______（不一定是错误）
// 三类只看 prev1 高 nibble 的标签，在低 nibble 表中处处为 1。
inline constexpr std::uint8_t CARRY = TOO_SHORT | TOO_LONG | TWO_CONTS;

// 以 prev1 的高 nibble 为索引。
inline constexpr std::array<std::uint8_t, 16> kByte1High = {
    TOO_LONG, TOO_LONG, TOO_LONG, TOO_LONG, // 0..7：ASCII
    TOO_LONG, TOO_LONG, TOO_LONG, TOO_LONG,
    TWO_CONTS, TWO_CONTS, TWO_CONTS, TWO_CONTS, // 8..B：continuation
    TOO_SHORT | OVERLONG_2,                     // C：两字节首字节（含 C0、C1）
    TOO_SHORT,                                  // D：两字节首字节
    TOO_SHORT | OVERLONG_3 | SURROGATE,         // E：三字节首字节
    TOO_SHORT | TOO_LARGE | TOO_LARGE_1000 | OVERLONG_4, // F：四字节首字节与 F5..FF
};

// 以 prev1 的低 nibble 为索引。
inline constexpr std::array<std::uint8_t, 16> kByte1Low = {
    CARRY | OVERLONG_3 | OVERLONG_2 | OVERLONG_4, // 0：C0、E0、F0
    CARRY | OVERLONG_2,                           // 1：C1
    CARRY,
    CARRY,
    CARRY | TOO_LARGE,                  // 4：F4
    CARRY | TOO_LARGE | TOO_LARGE_1000, // 5..F：F5..FF
    CARRY | TOO_LARGE | TOO_LARGE_1000,
    CARRY | TOO_LARGE | TOO_LARGE_1000,
    CARRY | TOO_LARGE | TOO_LARGE_1000,
    CARRY | TOO_LARGE | TOO_LARGE_1000,
    CARRY | TOO_LARGE | TOO_LARGE_1000,
    CARRY | TOO_LARGE | TOO_LARGE_1000,
    CARRY | TOO_LARGE | TOO_LARGE_1000,
    CARRY | TOO_LARGE | TOO_LARGE_1000 | SURROGATE, // D：ED
    CARRY | TOO_LARGE | TOO_LARGE_1000,
    CARRY | TOO_LARGE | TOO_LARGE_1000,
};

// 以当前字节的高 nibble 为索引。
inline constexpr std::array<std::uint8_t, 16> kByte2High = {
    TOO_SHORT, TOO_SHORT, TOO_SHORT, TOO_SHORT, // 0..7：ASCII
    TOO_SHORT, TOO_SHORT, TOO_SHORT, TOO_SHORT,
    TOO_LONG | OVERLONG_2 | TWO_CONTS | OVERLONG_3 | TOO_LARGE_1000 | OVERLONG_4, // 8
    TOO_LONG | OVERLONG_2 | TWO_CONTS | OVERLONG_3 | TOO_LARGE,                   // 9
    TOO_LONG | OVERLONG_2 | TWO_CONTS | SURROGATE | TOO_LARGE,                    // A
    TOO_LONG | OVERLONG_2 | TWO_CONTS | SURROGATE | TOO_LARGE,                    // B
    TOO_SHORT, TOO_SHORT, TOO_SHORT, TOO_SHORT, // C..F：首字节
};

// 相邻两字节的错误标签：三次查表之与。标量模型，供测试与正文手算对照。
constexpr std::uint8_t special_cases(std::uint8_t prev1, std::uint8_t cur) {
  return kByte1High[prev1 >> 4] & kByte1Low[prev1 & 0x0F] & kByte2High[cur >> 4];
}

// ---- 练习 ----
// validate_streaming（推荐）：输入分成任意多个 chunk 依次喂入，finish() 返回
// 全部 chunk 拼接后是否合法。finish() 之后不再调用 feed()。
struct Utf8Stream {
  void feed(Bytes chunk);
  bool finish();

  unsigned need = 0;      // 当前字符还欠几个 continuation byte
  std::uint8_t lo = 0x80; // 下一字节的允许范围（need > 0 时有意义）
  std::uint8_t hi = 0xBF;
  bool ok = true; // 已读部分尚未发现错误
};

// first_error（实践）：in 合法时返回 in.size()；否则返回使 in[0..p) 合法的最大 p，
// 即首个出错字符的起点（出错的首字节，或多余的 continuation byte）。
using FirstErrorFn = std::size_t(Bytes in);
std::size_t first_error_scalar(Bytes in);
std::size_t first_error_avx512(Bytes in);
std::size_t first_error_neon(Bytes in);

inline std::vector<Impl<FirstErrorFn>> first_error_impls() {
  std::vector<Impl<FirstErrorFn>> v{{"scalar", first_error_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", first_error_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", first_error_neon});
#endif
  return v;
}
} // namespace simd::ch13
