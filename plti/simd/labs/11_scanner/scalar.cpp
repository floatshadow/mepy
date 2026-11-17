#include "kernels.hpp"

namespace simd::ch11 {
std::size_t skip_ident_scalar(Bytes input, std::size_t from) {
  std::size_t i = from;
  while (i < input.size() && ident_continue_table[input[i]]) {
    ++i;
  }
  return i;
}

std::size_t skip_string_scalar(Bytes input, std::size_t from) {
  std::size_t i = from;
  while (i < input.size() && input[i] != '"' && input[i] != '\\') {
    ++i;
  }
  return i;
}

std::size_t skip_line_scalar(Bytes input, std::size_t from) {
  std::size_t i = from;
  while (i < input.size() && input[i] != '\n') {
    ++i;
  }
  return i;
}

std::size_t string_end_scalar(Bytes input, std::size_t from) {
  for (std::size_t i = from; i < input.size(); ++i) {
    if (input[i] == '"') {
      return i;
    }
    if (input[i] == '\\') {
      ++i; // 跳过被转义的字节；它若越过末尾，循环条件结束扫描
    }
  }
  return input.size();
}
} // namespace simd::ch11
