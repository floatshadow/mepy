#pragma once
// 各章共用的小工具：字节视图、实现列表和练习占位。
#include <cstddef>
#include <cstdint>
#include <span>
#include <stdexcept>
#include <string_view>

namespace simd {
using Bytes = std::span<const std::uint8_t>;
using MutableBytes = std::span<std::uint8_t>;

inline Bytes bytes(std::string_view s) {
  return {reinterpret_cast<const std::uint8_t *>(s.data()), s.size()};
}

// 同一契约的一个实现。测试遍历 impls() 返回的列表，逐个与标量参考对照。
template <class F> struct Impl {
  std::string_view name;
  F *fn;
};

// 练习尚未完成时抛出 Todo；测试捕获它并标记为 skipped。
struct Todo : std::logic_error {
  using std::logic_error::logic_error;
};
[[noreturn]] inline void todo(const char *exercise) { throw Todo(exercise); }
} // namespace simd
