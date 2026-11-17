#pragma once
#include <cstddef>
#include <cstdint>
#include <string_view>

namespace simd {
enum class Backend : std::uint8_t { automatic, scalar, autovec, avx512, neon };
using CountEqual = std::size_t (*)(const std::uint8_t *, std::size_t, std::uint8_t);
std::string_view name(Backend backend);
// 本构建包含该后端，且当前 CPU 能执行它。
bool available(Backend backend);
// automatic 的选择：依次尝试 avx512、neon，都不可用时用 scalar。autovec 只在显式指定时使用。
Backend best_backend();
// 先分派再计时，可把检测开销与 kernel 开销分开。
// 强制选择不可用的后端会抛出 invalid_argument，不会静默回退。
CountEqual resolve(Backend backend = Backend::automatic);

// 返回 [p, p+n) 中等于 value 的字节数，只读取这 n 个字节。
// n=0 时允许 p=nullptr；输入无需对齐或 padding。每次调用都经过 resolve。
std::size_t count_equal(const std::uint8_t *p, std::size_t n, std::uint8_t value,
                        Backend backend = Backend::automatic);
namespace detail {
std::size_t count_scalar(const std::uint8_t *, std::size_t, std::uint8_t);
std::size_t count_autovec(const std::uint8_t *, std::size_t, std::uint8_t);
// 原生函数仅供分派器引用；调用者通过 resolve 检查运行条件。
std::size_t count_avx512(const std::uint8_t *, std::size_t, std::uint8_t);
std::size_t count_neon(const std::uint8_t *, std::size_t, std::uint8_t);
} // namespace detail
} // namespace simd
