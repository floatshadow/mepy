#include "kernels.hpp"

namespace simd::ch11 {
std::vector<Token> tokenize_scalar(Bytes input) {
  std::vector<Token> out;
  State s = State::normal;
  std::size_t start = 0;
  for (std::size_t i = 0; i < input.size(); ++i) {
    s = step(s, input[i], i, start, out);
  }
  finish_state(s, start, input.size(), out);
  return out;
}

std::vector<Token> tokenize_fast(Bytes input, const Skippers &skip) {
  const std::size_t n = input.size();
  std::vector<Token> out;
  State s = State::normal;
  std::size_t start = 0;
  for (std::size_t i = 0; i < n; ++i) {
    // 三个状态先快进到本状态的第一个事件。快进跳过的字节在 step 中都不改变状态。
    switch (s) {
    case State::identifier:
      i = skip.ident(input, i);
      break;
    case State::string:
      i = skip.string(input, i);
      break;
    case State::line_comment:
      i = skip.line(input, i);
      break;
    default:
      break;
    }
    if (i == n) {
      break;
    }
    // 事件字节与其他状态下的字节都交给同一个 step。
    s = step(s, input[i], i, start, out);
  }
  finish_state(s, start, n, out);
  return out;
}

std::vector<Token> tokenize_fast(Bytes input) {
  static const Skippers best = skippers_impls().back().skip;
  return tokenize_fast(input, best);
}

std::size_t string_end_one(Bytes input, std::size_t from, SkipFn *skip) {
  const std::size_t n = input.size();
  std::size_t i = from;
  while (true) {
    i = skip(input, i); // 普通前缀一次跳过
    if (i == n || input[i] == '"') {
      return i;
    }
    // 事件是反斜杠：它和被转义的字节一起消费。被转义的字节越过末尾时字符串未闭合。
    if (n - i <= 1) {
      return n;
    }
    i += 2;
  }
}
} // namespace simd::ch11
