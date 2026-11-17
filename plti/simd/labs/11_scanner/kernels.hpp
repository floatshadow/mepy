#pragma once
// 第 11 章：scanner 与 lexer，快进到有意义的位置。
#include "04_classification/kernels.hpp"
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace simd::ch11 {
// ---- 小语言的契约 ----
// 输入视为字节序列。
//   identifier  [A-Za-z_][A-Za-z0-9_]*
//   integer     [0-9]+，其后紧跟 [A-Za-z_] 是错误（例如 12ab、0x1F）
//   symbol      ( ) , ; 各自成一个长度为 1 的 token
//   string      "..."，反斜杠使下一个字节不结束字符串；内容可以是任意字节，
//               包括 LF、控制字符与非 ASCII。token 范围包含两端引号
//   注释        // 到 LF 为止，LF 本身是空白；内容可以是任意字节；可以在 EOF 结束
//   空白        空格、TAB、LF、CR
// 字符串和注释之外出现其他字节（包括非 ASCII、单独的 /）是错误。
enum class Kind : std::uint8_t { identifier, integer, symbol, string };

struct Token {
  Kind kind;
  std::size_t offset, length;
  bool operator==(const Token &) const = default;
};

// 错误一律抛 LexError。offset 是绝对字节位置：
//   非法字节        该字节的位置
//   整数后紧跟字母  该字母的位置
//   单独的 /        该 / 的位置
//   未闭合的字符串  开引号的位置
class LexError : public std::invalid_argument {
public:
  LexError(const char *reason, std::size_t offset)
      : std::invalid_argument(std::string(reason) + "（字节 " + std::to_string(offset) + "）"),
        offset_(offset) {}
  std::size_t offset() const { return offset_; }

private:
  std::size_t offset_;
};

constexpr bool is_digit(std::uint8_t x) { return static_cast<std::uint8_t>(x - '0') <= 9; }
// x | 0x20 把 'A'..'Z' 映射到 'a'..'z'，不改变 'a'..'z'，其他字节映射后都不在 'a'..'z' 中。
constexpr bool is_ident_start(std::uint8_t x) {
  return static_cast<std::uint8_t>((x | 0x20) - 'a') <= 25 || x == '_';
}
constexpr bool is_ident_continue(std::uint8_t x) { return is_ident_start(x) || is_digit(x); }
constexpr bool is_space(std::uint8_t x) {
  return x == ' ' || x == '\t' || x == '\n' || x == '\r';
}
constexpr bool is_symbol(std::uint8_t x) { return x == '(' || x == ')' || x == ',' || x == ';'; }

// 标量 lexer 的常见写法：把字符类预先算成 256 项表，每个字节查一次表。
// 上面的 is_ident_continue 由三个短路条件组成，在字母、数字与 '_' 随机混合的输入上
// 每个字节都可能误预测一次分支，查表没有依赖输入的分支。
inline constexpr std::array<bool, 256> ident_continue_table = [] {
  std::array<bool, 256> t{};
  for (unsigned x = 0; x < 256; ++x) {
    t[x] = is_ident_continue(static_cast<std::uint8_t>(x));
  }
  return t;
}();

// ---- 状态机 ----
// slash 是"刚读到一个 /，还要看下一个字节"；string_escape 是"刚读到字符串中的反斜杠"。
enum class State : std::uint8_t {
  normal,
  identifier,
  integer,
  string,
  string_escape,
  line_comment,
  slash
};

namespace detail {
// Normal 状态下的一个字节：空白与符号不改变状态，其余字节开始一个多字节 token。
inline State start_token(std::uint8_t x, std::size_t pos, std::size_t &start,
                         std::vector<Token> &out) {
  if (is_space(x)) {
    return State::normal;
  }
  if (is_symbol(x)) {
    out.push_back({Kind::symbol, pos, 1});
    return State::normal;
  }
  start = pos;
  if (is_ident_start(x)) {
    return State::identifier;
  }
  if (is_digit(x)) {
    return State::integer;
  }
  if (x == '"') {
    return State::string;
  }
  if (x == '/') {
    return State::slash;
  }
  throw LexError("非法字节", pos);
}
} // namespace detail

// 状态 s 下读入绝对位置 pos 上的字节 x，返回新状态。开始一个多字节 token 时把 start
// 设为 pos；token 结束时写入 out；错误时抛 LexError。每个字节恰好经过一次 step。
inline State step(State s, std::uint8_t x, std::size_t pos, std::size_t &start,
                  std::vector<Token> &out) {
  switch (s) {
  case State::normal:
    return detail::start_token(x, pos, start, out);
  case State::identifier:
    if (ident_continue_table[x]) {
      return s;
    }
    // x 结束标识符，它本身还要在 Normal 状态下处理一次。
    out.push_back({Kind::identifier, start, pos - start});
    return detail::start_token(x, pos, start, out);
  case State::integer:
    if (is_digit(x)) {
      return s;
    }
    if (is_ident_start(x)) {
      throw LexError("整数后紧跟字母", pos);
    }
    out.push_back({Kind::integer, start, pos - start});
    return detail::start_token(x, pos, start, out);
  case State::string:
    if (x == '"') {
      out.push_back({Kind::string, start, pos + 1 - start});
      return State::normal;
    }
    return x == '\\' ? State::string_escape : s;
  case State::string_escape: // 被转义的字节不解释
    return State::string;
  case State::line_comment:
    return x == '\n' ? State::normal : s;
  case State::slash:
    if (x != '/') {
      throw LexError("单独的 /", start);
    }
    return State::line_comment;
  }
  return s; // 不可达：switch 覆盖了全部状态
}

// 输入在绝对位置 end 结束时处理状态 s：输出未结束的 identifier / integer，
// 对字符串与待定 / 抛 LexError。
inline void finish_state(State s, std::size_t start, std::size_t end, std::vector<Token> &out) {
  switch (s) {
  case State::normal:
  case State::line_comment: // 注释可以在 EOF 结束，不要求 LF
    return;
  case State::identifier:
    out.push_back({Kind::identifier, start, end - start});
    return;
  case State::integer:
    out.push_back({Kind::integer, start, end - start});
    return;
  case State::string:
  case State::string_escape:
    throw LexError("未闭合的字符串", start);
  case State::slash:
    throw LexError("单独的 /", start);
  }
}

// 逐字节状态机，本章的参考实现。
std::vector<Token> tokenize_scalar(Bytes input);

// ---- 跳跃函数 ----
// 要求 from <= input.size()。返回 [from, input.size()) 中第一个事件字节的位置，
// 没有事件时返回 input.size()。只读 input 范围内的字节；from == input.size() 时不读内存。
//   skip_ident   事件：不属于 [A-Za-z0-9_] 的字节
//   skip_string  事件：引号或反斜杠
//   skip_line    事件：LF
using SkipFn = std::size_t(Bytes input, std::size_t from);
std::size_t skip_ident_scalar(Bytes input, std::size_t from);
std::size_t skip_string_scalar(Bytes input, std::size_t from);
std::size_t skip_line_scalar(Bytes input, std::size_t from);
std::size_t skip_ident_avx512(Bytes input, std::size_t from);
std::size_t skip_string_avx512(Bytes input, std::size_t from);
std::size_t skip_line_avx512(Bytes input, std::size_t from);
std::size_t skip_ident_neon(Bytes input, std::size_t from);
std::size_t skip_string_neon(Bytes input, std::size_t from);
std::size_t skip_line_neon(Bytes input, std::size_t from);

// [A-Za-z0-9_] 在 16x16 网格上分成四个矩形（第 4 章的表生成器）：
// 行 3 列 0..9（数字），行 {4,6} 列 1..F（A..O、a..o），行 {5,7} 列 0..A（P..Z、p..z），
// 行 5 列 F（'_'）。
constexpr std::uint16_t nibble_range(unsigned first, unsigned last) {
  return static_cast<std::uint16_t>(((2u << last) - 1) & ~((1u << first) - 1));
}
inline constexpr std::array<ch04::Rect, 4> ident_rects{{
    {ch04::nibble_set({3}), nibble_range(0x0, 0x9), 0x01},
    {ch04::nibble_set({4, 6}), nibble_range(0x1, 0xF), 0x02},
    {ch04::nibble_set({5, 7}), nibble_range(0x0, 0xA), 0x04},
    {ch04::nibble_set({5}), ch04::nibble_set({0xF}), 0x08},
}};
inline constexpr ch04::NibbleTables ident_tables = ch04::make_tables(ident_rects);
static_assert(ident_tables.lo == std::array<std::uint8_t, 16>{5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 2,
                                                              2, 2, 2, 10});
static_assert(ident_tables.hi ==
              std::array<std::uint8_t, 16>{0, 0, 0, 1, 2, 12, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0});
static_assert(ch04::tables_match(ident_tables, is_ident_continue));

// 一组跳跃函数。tokenize_fast 通过它们快进，测试逐组对照。
struct Skippers {
  SkipFn *ident;
  SkipFn *string;
  SkipFn *line;
};

struct NamedSkippers {
  std::string_view name;
  Skippers skip;
};

inline std::vector<NamedSkippers> skippers_impls() {
  std::vector<NamedSkippers> v{
      {"scalar", {skip_ident_scalar, skip_string_scalar, skip_line_scalar}}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", {skip_ident_avx512, skip_string_avx512, skip_line_avx512}});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", {skip_ident_neon, skip_string_neon, skip_line_neon}});
#endif
  return v;
}

// 与 tokenize_scalar 相同的状态机，在 identifier、string、line_comment 状态下用 skip 快进。
// 输出与错误都与 tokenize_scalar 相同。
std::vector<Token> tokenize_fast(Bytes input, const Skippers &skip);
// 用 skippers_impls() 的最后一项，即本机可用的原生实现。
std::vector<Token> tokenize_fast(Bytes input);

// ---- 练习 ----
// streaming_lexer（推荐）：输入分成若干 chunk 依次喂入。所有 chunk 拼接后的输出与错误
// 必须与 tokenize_scalar 相同，错误位置是相对整个输入的绝对位置。错误可以在 feed 或 finish
// 中抛出。finish 之后对象不再使用。
class Lexer {
public:
  void feed(Bytes chunk);
  std::vector<Token> finish();

private:
  // 在这里加入跨 chunk 的状态（11.6 节）。
};

// multi_event（实践）：from 指向开引号之后的第一个字节。返回闭引号的位置；
// 字符串到 input.size() 仍未闭合时返回 input.size()。读内存的约束同 SkipFn。
using StringEndFn = std::size_t(Bytes input, std::size_t from);
// 参考实现：逐字节扫描。
std::size_t string_end_scalar(Bytes input, std::size_t from);
// 11.3 节的写法：每次用 skip 找下一个事件，一次处理一个事件。
std::size_t string_end_one(Bytes input, std::size_t from, SkipFn *skip);
// 练习：每块提取全部事件位置，在块内依次处理。
std::size_t string_end_multi_avx512(Bytes input, std::size_t from);
std::size_t string_end_multi_neon(Bytes input, std::size_t from);

inline std::vector<Impl<StringEndFn>> string_end_multi_impls() {
  std::vector<Impl<StringEndFn>> v{{"scalar", string_end_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512_multi", string_end_multi_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon_multi", string_end_multi_neon});
#endif
  return v;
}
} // namespace simd::ch11
