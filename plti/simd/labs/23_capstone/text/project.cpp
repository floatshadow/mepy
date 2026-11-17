// 项目 A 的实现。先写标量版本让 Ch23ProjectA.* 通过，再在同一目录新增 x86.cpp 与 neon.cpp。
// 完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "project.hpp"

namespace simd::ch23::text {
void CsvImporter::feed(Bytes) { todo("CsvImporter::feed"); }
std::vector<Field> CsvImporter::finish() { todo("CsvImporter::finish"); }

std::string unescape(Bytes) { todo("unescape"); }
std::vector<U64Cell> column_u64(Bytes, std::size_t, std::span<const Field>, std::size_t) {
  todo("column_u64");
}
} // namespace simd::ch23::text
