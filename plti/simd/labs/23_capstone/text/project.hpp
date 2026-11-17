#pragma once
// 第 23 章项目 A：流式 CSV 导入器。
// 方言、Field 与 CsvError 沿用第 12 章，数字转换沿用第 15 章 parse_u64 的契约。
#include "12_json_csv/kernels.hpp"
#include "15_numbers/kernels.hpp"
#include "simd/lab.hpp"
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <vector>

namespace simd::ch23::text {
using ch12::CsvError;
using ch12::Field;

// 坐标：Field::offset 与 CsvError::offset 都是整个流中的绝对字节位置。
// 第一个 chunk 的第一个字节是 0，chunk 边界不重置坐标。
// 语义参考：把全部 chunk 依次拼接成 s，finish 的返回值等于 ch12::csv_fields_scalar(s)，
// 抛出的 CsvError 的 offset 也与它相同。
// 生命周期：feed 返回后不再引用 chunk 的内存，调用者可以立即复用缓冲区。
// 同一个对象只在一个线程中使用。
class CsvImporter {
public:
  // 消费 chunk 的全部字节，chunk 可以为空。读到违规字节时抛 CsvError。
  // 抛出异常之后对象只能析构。finish 之后再调用抛 std::logic_error。
  void feed(Bytes chunk);
  // 提交 EOF，按出现顺序返回全部字段。输入以未闭合的引号或 CR 结束时抛 CsvError，
  // offset 为流的总长度。空流返回空 vector，空行是一个空字段。再次调用抛 std::logic_error。
  std::vector<Field> finish();

private:
  // 由读者补充。跨 chunk 的状态见第 12 章 12.8 节：字段状态、pending_cr、当前字段起点、
  // 闭引号位置、行号与列号，另加已消费的字节数、已产生的字段与是否已 finish。
};

// ---- 第二阶段 ----
// 反转义一个字段的内容：把每个 "" 换成一个 "。content 是 finish 输出的某个字段覆盖的字节，
// 其中的引号因而成对出现。出现不成对的引号时抛 std::invalid_argument。
std::string unescape(Bytes content);

struct U64Cell {
  std::size_t row;
  // 字段内容满足 ch15::parse_u64_scalar 的成功条件时为其值，否则为 nullopt。
  std::optional<std::uint64_t> value;
  bool operator==(const U64Cell &) const = default;
};

// window 存放流中 [base, base + window.size()) 的字节，fields 是 finish 的输出或其中一段。
// 对 fields 中列号为 column 的每个字段，按它在 fields 中的顺序输出一项。缺少该列的记录不输出。
// 引号字段按内容解析，"7" 的值是 7。该列的某个字段不完全落在窗口内时抛 std::out_of_range。
std::vector<U64Cell> column_u64(Bytes window, std::size_t base, std::span<const Field> fields,
                                std::size_t column);
} // namespace simd::ch23::text
