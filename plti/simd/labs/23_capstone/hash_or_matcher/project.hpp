#pragma once
// 第 23 章项目 C：日志多模式扫描。
// 模式与输出沿用第 16 章练习 multi_pattern 的契约，原生后端从 ch16::find_all_* 的
// 两位置预筛选出发。哈希表路线只在正文中给出规格。
#include "16_matching/kernels.hpp"
#include "simd/lab.hpp"
#include <cstddef>
#include <span>
#include <string_view>
#include <vector>

namespace simd::ch23::matcher {
// offset 是绝对字节位置，pattern 是模式在 patterns 中的下标。按 (offset, pattern) 比较。
using ch16::Match;

inline constexpr std::size_t kMaxPatterns = 4;
inline constexpr std::size_t kMaxPatternLength = 16;

// 返回全部匹配：input[offset, offset + m) 等于 patterns[pattern]，保留重叠，
// 按 (offset, pattern) 递增。同一个串出现两次时两个下标都输出。
// patterns 必须有 1..4 个，每个长度 1..16，否则抛 std::invalid_argument。
std::vector<Match> scan(Bytes input, std::span<const std::string_view> patterns);

// 流式版本。M 是最长模式的长度，T 是包括本次 chunk 在内已喂入的总字节数。
// 同一个对象只在一个线程中使用。
class StreamScanner {
public:
  // 复制模式的内容，构造之后不再引用调用者的字符串。模式非法时抛 std::invalid_argument。
  explicit StreamScanner(std::span<const std::string_view> patterns);
  // 返回 offset + M <= T 且尚未返回过的全部匹配。这些起点之后的 M 个字节都已到达，
  // 以后不会再出现更小的 offset，所以输出保持全局排序。
  // 返回后不再引用 chunk，内部至多保留最后 M - 1 个字节。
  std::vector<Match> feed(Bytes chunk);
  // 返回剩余的匹配。各次 feed 与 finish 的返回值依次拼接，等于 scan(全部输入, patterns)。
  // finish 之后再调用 feed 或 finish 抛 std::logic_error。
  std::vector<Match> finish();

private:
  // 由读者补充：模式的副本、跨 chunk 的后缀（至多 M - 1 字节）、T 与是否已 finish。
};
} // namespace simd::ch23::matcher
