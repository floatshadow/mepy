// 项目 B 的实现。先写标量版本让 Ch23ProjectB.* 通过，再在同一目录新增 x86.cpp 与 neon.cpp。
// 完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "project.hpp"

namespace simd::ch23::index {
EncodedSet encode(std::span<const std::uint32_t>) { todo("index::encode"); }
std::vector<std::uint32_t> decode(const EncodedSet &) { todo("index::decode"); }
std::vector<std::uint32_t> intersect(const EncodedSet &, const EncodedSet &) {
  todo("index::intersect");
}
} // namespace simd::ch23::index
