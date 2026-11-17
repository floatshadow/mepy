#include "kernels.hpp"
#include "04_classification/kernels.hpp"

namespace simd::ch12 {
void structural_positions_scalar(Bytes chunk, JsonState &state, std::vector<std::size_t> &out) {
  for (std::size_t i = 0; i < chunk.size(); ++i) {
    const std::uint8_t x = chunk[i];
    const bool escaped = state.odd_backslashes; // 紧邻 x 之前的反斜杠个数为奇数
    // 未被转义的反斜杠使奇偶性变为奇数，被转义的反斜杠与其他字节都让它归零。
    state.odd_backslashes = x == '\\' && !escaped;
    if (x == '"' && !escaped) {
      state.in_string = !state.in_string;
    } else if (!state.in_string && ch04::is_structural_scalar(x)) {
      out.push_back(state.offset + i);
    }
  }
  state.offset += chunk.size();
}

std::vector<Field> csv_fields_scalar(Bytes in) {
  enum class State { FieldStart, Unquoted, Quoted, AfterQuote };
  std::vector<Field> fields;
  State state = State::FieldStart;
  bool pending_cr = false; // 上一个字节是字段外的 CR，下一个字节必须是 LF
  std::size_t start = 0;   // 当前字段内容的起点
  std::size_t end = 0;     // 引号字段的闭引号位置
  std::size_t row = 0, column = 0;
  for (std::size_t i = 0; i < in.size(); ++i) {
    const std::uint8_t x = in[i];
    if (pending_cr) {
      if (x != '\n') {
        throw CsvError("CR 之后不是 LF", i);
      }
      pending_cr = false;
      ++row;
      column = 0;
      state = State::FieldStart;
      continue;
    }
    // 在 [start, stop) 处结束当前字段。x 是分隔符或行尾。
    const auto finish = [&](std::size_t stop) {
      fields.push_back({start, stop - start, row, column});
      if (x == ',') {
        ++column;
      } else if (x == '\n') {
        ++row;
        column = 0;
      } else {
        pending_cr = true; // x == '\r'，行号在 LF 处推进
      }
      state = State::FieldStart;
    };
    const bool separator = x == ',' || x == '\n' || x == '\r';
    switch (state) {
    case State::FieldStart:
      if (x == '"') {
        state = State::Quoted;
        start = i + 1;
      } else if (separator) {
        start = i;
        finish(i); // 空字段
      } else {
        state = State::Unquoted;
        start = i;
      }
      break;
    case State::Unquoted:
      if (x == '"') {
        throw CsvError("未加引号的字段中出现引号", i);
      }
      if (separator) {
        finish(i);
      }
      break;
    case State::Quoted:
      if (x == '"') {
        state = State::AfterQuote;
        end = i;
      }
      break;
    case State::AfterQuote:
      if (x == '"') {
        state = State::Quoted; // "" 是内容中的一个引号
      } else if (separator) {
        finish(end);
      } else {
        throw CsvError("闭引号之后不是分隔符或行尾", i);
      }
      break;
    }
  }
  if (pending_cr) {
    throw CsvError("输入以 CR 结束", in.size());
  }
  switch (state) {
  case State::Quoted:
    throw CsvError("引号字段没有闭合", in.size());
  case State::Unquoted:
    fields.push_back({start, in.size() - start, row, column});
    break;
  case State::AfterQuote:
    fields.push_back({start, end - start, row, column});
    break;
  case State::FieldStart:
    // 逗号之后到达末尾时还有一个空字段。行首到达末尾时没有新记录。
    if (column > 0) {
      fields.push_back({in.size(), 0, row, column});
    }
    break;
  }
  return fields;
}
} // namespace simd::ch12
