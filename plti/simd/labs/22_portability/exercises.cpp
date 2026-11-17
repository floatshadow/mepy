// 第 22 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#include <stdexcept>

namespace simd::ch22 {
bool lower_ascii_available(Backend) { todo("lower_ascii_available"); }
LowerFn *resolve_lower_ascii(Backend) { todo("resolve_lower_ascii"); }
} // namespace simd::ch22
