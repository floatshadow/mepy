// 第 19 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "kernels.hpp"
#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace simd::ch19 {
std::int64_t sum_where_lt_scalar(std::span<const std::int32_t>, std::span<const std::int32_t>,
                                 std::int32_t, Representation) {
  todo("sum_where_lt_scalar");
}

#if defined(__x86_64__)
__attribute__((target("avx512f"))) std::int64_t
sum_where_lt_avx512(std::span<const std::int32_t>, std::span<const std::int32_t>, std::int32_t,
                    Representation) {
  todo("sum_where_lt_avx512");
}
#elif defined(__aarch64__)
std::int64_t sum_where_lt_neon(std::span<const std::int32_t>, std::span<const std::int32_t>,
                               std::int32_t, Representation) {
  todo("sum_where_lt_neon");
}
#endif

std::optional<std::uint64_t> Table::find_counted(std::string_view, ProbeStats &) const {
  todo("Table::find_counted");
}
} // namespace simd::ch19
