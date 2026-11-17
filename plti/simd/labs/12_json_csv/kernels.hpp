#pragma once
// 第 12 章：JSON 结构索引与 CSV。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace simd::ch12 {
// ---- JSON 结构标点 ----
// 两次调用之间需要保留的全部状态。offset 是本 chunk 第一个字节的绝对位置。
struct JsonState {
  bool in_string = false;       // 上一个字节之后是否位于字符串内
  bool odd_backslashes = false; // 上一个字节之后，紧邻的连续反斜杠个数是否为奇数
  std::size_t offset = 0;
};

// 把 chunk 中位于字符串外的 { } [ ] : , 的绝对位置按递增顺序追加到 out，并更新 state。
// 引号前紧邻的连续反斜杠个数为奇数时，该引号被转义，不改变字符串状态。
// 反斜杠规则在字符串内外一律适用。不验证 JSON 语法。
// 任意切分输入并依次调用，out 与最终 state 都与一次处理整个输入相同。
using StructuralFn = void(Bytes chunk, JsonState &state, std::vector<std::size_t> &out);
void structural_positions_scalar(Bytes chunk, JsonState &state, std::vector<std::size_t> &out);
// 位图版本。_serial 用逐位循环计算转义位图，另一个用位并行的进位技巧。
void structural_positions_avx512_serial(Bytes chunk, JsonState &state,
                                        std::vector<std::size_t> &out);
void structural_positions_avx512(Bytes chunk, JsonState &state, std::vector<std::size_t> &out);
void structural_positions_neon_serial(Bytes chunk, JsonState &state,
                                      std::vector<std::size_t> &out);
void structural_positions_neon(Bytes chunk, JsonState &state, std::vector<std::size_t> &out);

inline std::vector<Impl<StructuralFn>> structural_positions_impls() {
  std::vector<Impl<StructuralFn>> v{{"scalar", structural_positions_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  // prefix XOR 用第 6 章的 PCLMULQDQ 版本，它是独立于 AVX-512 的扩展。
  if (cpu::avx512bw() && cpu::pclmul()) {
    v.push_back({"avx512_serial", structural_positions_avx512_serial});
    v.push_back({"avx512", structural_positions_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon_serial", structural_positions_neon_serial});
  v.push_back({"neon", structural_positions_neon});
#endif
  return v;
}

// ---- 转义位图 ----
// backslash 是一块的反斜杠位图，只有低 width 位有效，width 属于 1..64，width 以上的位必须为 0。
// odd 进入时是块前的反斜杠奇偶性，返回时是块末的奇偶性。
// escaped_serial 返回 E：bit i 为 1 当且仅当位置 i 之前紧邻奇数个连续反斜杠。
// escaped_bitpar 返回 E & ~backslash，即只保留 run 之后的那个位置。
// 两者在引号位置上相同，因为引号不是反斜杠。返回值在 width 以上的位为 0。
using EscapeFn = std::uint64_t(std::uint64_t backslash, unsigned width, bool &odd);
// 两者都写成 inline，原生实现的块循环可以把它们内联。
inline std::uint64_t escaped_serial(std::uint64_t backslash, unsigned width, bool &odd) {
  if (backslash == 0 && !odd) {
    return 0; // 没有反斜杠时 E 为 0，奇偶性保持为偶
  }
  std::uint64_t escaped = 0;
  for (unsigned i = 0; i < width; ++i) {
    escaped |= std::uint64_t{odd} << i;
    odd = ((backslash >> i) & 1) != 0 && !odd;
  }
  return escaped;
}

inline std::uint64_t escaped_bitpar(std::uint64_t backslash, unsigned width, bool &odd) {
  constexpr std::uint64_t even_bits = 0x5555555555555555; // 偶数位置
  const std::uint64_t carry_in = odd ? 1 : 0;
  // run 的起点：本位是反斜杠，前一位不是。上一块的 run 延续到 bit 0 时，bit 0 也算起点。
  const std::uint64_t starts = backslash & ~(backslash << 1);
  // 上一块以奇数长度 k 的 run 结束时，延续到本块的 run 实际起于位置 -k，它是奇数位置，
  // 所以把 bit 0 从偶数位置中去掉。
  const std::uint64_t even_start_mask = even_bits ^ carry_in;
  const std::uint64_t even_starts = starts & even_start_mask;
  const std::uint64_t odd_starts = starts & ~even_start_mask;
  // 在 run 的起点加 1，进位穿过整个 run，落在 run 之后的第一个位置。
  const std::uint64_t even_carries = backslash + even_starts;
  std::uint64_t odd_carries = backslash + odd_starts;
  // 只有奇数位置起始的 run 延伸到 bit 63 时长度为奇数，它的进位溢出 64 位。
  const bool overflow = odd_carries < backslash;
  // 上一块的奇数 run 在 bit 0 之前结束时，bit 0 本身被转义。
  odd_carries |= carry_in;
  const std::uint64_t even_ends = even_carries & ~backslash;
  const std::uint64_t odd_ends = odd_carries & ~backslash;
  // 起点与终点奇偶不同，当且仅当 run 长度为奇数。
  const std::uint64_t escaped = (even_ends & ~even_bits) | (odd_ends & even_bits);
  if (width >= 64) {
    odd = overflow;
    return escaped;
  }
  // width 以上的位置不是反斜杠，所以 bit width 恰好表示块末的 run 长度是否为奇数。
  odd = ((escaped >> width) & 1) != 0;
  return escaped & ((std::uint64_t{1} << width) - 1);
}

// ---- CSV 字段边界 ----
// 方言：逗号分隔，字段可用双引号包围，引号字段内的 "" 表示一个内容引号，
// 行尾是 LF 或 CRLF，最后一行可以没有行尾。空行是只有一个空字段的记录。
// 引号字段的范围不含包围它的两个引号，内容中的 "" 原样保留，反转义是独立的一步。
struct Field {
  std::size_t offset; // 内容的第一个字节
  std::size_t length;
  std::size_t row; // 从 0 开始的记录编号
  std::size_t column;
  bool operator==(const Field &) const = default;
};

// 输入不符合方言时抛出 CsvError，offset 是第一个违规字节的位置（输入提前结束时为输入长度）。
struct CsvError : std::runtime_error {
  std::size_t offset;
  CsvError(const char *what, std::size_t at) : std::runtime_error(what), offset(at) {}
};

std::vector<Field> csv_fields_scalar(Bytes in);

// ---- 练习 ----
// csv_quote_mask（推荐）：in 是符合方言的完整输入。按递增顺序返回位于引号字段外的
// ',' 与 '\n' 的位置。CRLF 中只报告 '\n'。
using CsvSeparatorsFn = std::vector<std::size_t>(Bytes in);
std::vector<std::size_t> csv_separators_scalar(Bytes in);
std::vector<std::size_t> csv_separators_avx512(Bytes in);
std::vector<std::size_t> csv_separators_neon(Bytes in);

inline std::vector<Impl<CsvSeparatorsFn>> csv_separators_impls() {
  std::vector<Impl<CsvSeparatorsFn>> v{{"scalar", csv_separators_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", csv_separators_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", csv_separators_neon});
#endif
  return v;
}

// token_starts（实践）：in 是完整输入。按递增顺序返回结构标点的位置与 token 起点的并集。
// 设 inside(i) 为读入位置 i 之前的字符串状态（规则同 structural_positions），
// scalar(i) 为"字节 i 既不是空白也不是结构标点"。位置 i 是 token 起点当且仅当
// !inside(i) && scalar(i)，并且 i 是有效引号（字符串起点），或 i == 0，
// 或位置 i - 1 不满足 !inside(i - 1) && scalar(i - 1)。空白是 0x20、0x09、0x0A、0x0D。
using TokenStartsFn = std::vector<std::size_t>(Bytes in);
std::vector<std::size_t> token_starts_scalar(Bytes in);
std::vector<std::size_t> token_starts_avx512(Bytes in);
std::vector<std::size_t> token_starts_neon(Bytes in);

inline std::vector<Impl<TokenStartsFn>> token_starts_impls() {
  std::vector<Impl<TokenStartsFn>> v{{"scalar", token_starts_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", token_starts_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", token_starts_neon});
#endif
  return v;
}
} // namespace simd::ch12
