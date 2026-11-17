#pragma once
// 第 22 章：分派、尾部与 SVE。
#include "00_environment/count_equal.hpp"
#include "01_element_semantics/kernels.hpp"
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <cstddef>
#include <cstdint>
#include <vector>

namespace simd::ch22 {
// 契约与第 0 章的 count_equal 相同：返回 [p, p+n) 中等于 value 的字节数，
// 只读取这 n 个字节。n=0 时允许 p=nullptr，输入无需对齐或 padding。
using CountFn = std::size_t(const std::uint8_t *p, std::size_t n, std::uint8_t value);

// 三种尾部策略共用同一个主循环：每个完整块比较一次再 popcount。
// 策略一（标量尾部）直接用第 0 章的 detail::count_avx512 与 detail::count_neon。
// 策略二：剩余字节复制到已初始化的局部整块缓冲，比较结果与 valid mask 相与。
std::size_t count_equal_tail_buffer_avx512(const std::uint8_t *p, std::size_t n,
                                           std::uint8_t value);
std::size_t count_equal_tail_buffer_neon(const std::uint8_t *p, std::size_t n,
                                         std::uint8_t value);
// 策略三：带 mask 的 load 只读有效字节，被 mask 掉的元素不访问内存。
std::size_t count_equal_tail_masked_avx512(const std::uint8_t *p, std::size_t n,
                                           std::uint8_t value);
// SVE：每轮处理 svcntb() 个字节，由 whilelt 生成的 predicate 覆盖尾部。
std::size_t count_equal_sve(const std::uint8_t *p, std::size_t n, std::uint8_t value);
// 当前进程的 SVE 向量长度（字节），只在 cpu::sve() 为真时调用。
std::size_t sve_vector_bytes();

inline std::vector<Impl<CountFn>> count_equal_impls() {
  // 第 0 章的分派器回答"本构建有没有这个后端、CPU 能不能执行"。
  std::vector<Impl<CountFn>> v{{"scalar", resolve(Backend::scalar)}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (available(Backend::avx512)) {
    v.push_back({"tail_scalar_avx512", resolve(Backend::avx512)});
  }
  if (cpu::avx512bw()) {
    v.push_back({"tail_buffer_avx512", count_equal_tail_buffer_avx512});
    v.push_back({"tail_masked_avx512", count_equal_tail_masked_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  if (available(Backend::neon)) {
    v.push_back({"tail_scalar_neon", resolve(Backend::neon)});
  }
  v.push_back({"tail_buffer_neon", count_equal_tail_buffer_neon});
  if (cpu::sve()) {
    v.push_back({"sve", count_equal_sve});
  }
#endif
  return v;
}

// ---- 练习 ----
// port_a_kernel（推荐）：把第 1 章的 lower_ascii 接入第 0 章式的分派。
// lower_ascii_available(b)：本构建包含该后端，且当前 CPU 能执行它。automatic 与 scalar
// 总是可用，autovec 对 lower_ascii 不可用。
// resolve_lower_ascii(automatic) 依次尝试 avx512、neon，都不可用时返回 scalar。
// 强制选择不可用的后端抛出 std::invalid_argument，不静默回退。
using LowerFn = ch01::LowerFn;
bool lower_ascii_available(Backend backend);
LowerFn *resolve_lower_ascii(Backend backend = Backend::automatic);
} // namespace simd::ch22
