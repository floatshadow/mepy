// 项目 C 的实现。先写标量版本让 Ch23ProjectC.* 通过，再在同一目录新增 x86.cpp 与 neon.cpp。
// 完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "project.hpp"

namespace simd::ch23::matcher {
std::vector<Match> scan(Bytes, std::span<const std::string_view>) { todo("matcher::scan"); }

StreamScanner::StreamScanner(std::span<const std::string_view>) {
  todo("StreamScanner::StreamScanner");
}
std::vector<Match> StreamScanner::feed(Bytes) { todo("StreamScanner::feed"); }
std::vector<Match> StreamScanner::finish() { todo("StreamScanner::finish"); }
} // namespace simd::ch23::matcher
