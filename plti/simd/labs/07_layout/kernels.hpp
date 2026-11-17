#pragma once
// 第 7 章：布局、间接访问与冲突。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

namespace simd::ch07 {
// 一条记录占 8 字节：tag 在偏移 0，value 在偏移 4。AoS 原生实现依赖这个布局。
struct Record {
  std::uint32_t tag;
  std::uint32_t value;
};
static_assert(sizeof(Record) == 8 && alignof(Record) == 4);

// SoA：同一下标 i 在两个数组中描述同一条记录。要求 tags.size() == values.size()。
struct Columns {
  std::vector<std::uint32_t> tags;
  std::vector<std::uint32_t> values;
};
Columns to_soa(std::span<const Record> rows);

// select：把满足 tag == t 且 value >= threshold（无符号比较）的行号按递增顺序写到
// out[0..count)，返回 count。要求 rows.size() < 2^32（行号放得进 uint32_t），
// 且 out.size() >= rows.size()。实现可以写 out[0..rows.size()) 中任何位置，
// 返回后只有 out[0..count) 有定义。
using SelectAosFn = std::size_t(std::span<const Record> rows, std::uint32_t t,
                                std::uint32_t threshold, std::span<std::uint32_t> out);
using SelectSoaFn = std::size_t(const Columns &cols, std::uint32_t t, std::uint32_t threshold,
                                std::span<std::uint32_t> out);

std::size_t select_aos_scalar(std::span<const Record> rows, std::uint32_t t,
                              std::uint32_t threshold, std::span<std::uint32_t> out);
std::size_t select_aos_avx512(std::span<const Record> rows, std::uint32_t t,
                              std::uint32_t threshold, std::span<std::uint32_t> out);
std::size_t select_aos_neon(std::span<const Record> rows, std::uint32_t t, std::uint32_t threshold,
                            std::span<std::uint32_t> out);

std::size_t select_soa_scalar(const Columns &cols, std::uint32_t t, std::uint32_t threshold,
                              std::span<std::uint32_t> out);
std::size_t select_soa_avx512(const Columns &cols, std::uint32_t t, std::uint32_t threshold,
                              std::span<std::uint32_t> out);
std::size_t select_soa_neon(const Columns &cols, std::uint32_t t, std::uint32_t threshold,
                            std::span<std::uint32_t> out);

// 尾部用的标量循环：从第 begin 行扫到末尾，把绝对行号写到 out[0..)，返回个数。
std::size_t select_aos_from(std::span<const Record> rows, std::size_t begin, std::uint32_t t,
                            std::uint32_t threshold, std::uint32_t *out);
std::size_t select_soa_from(const Columns &cols, std::size_t begin, std::uint32_t t,
                            std::uint32_t threshold, std::uint32_t *out);

// 返回 std::vector 的包装：先 resize 到 rows.size()，调用后 resize 到实际个数。
template <class Input, class Fn>
std::vector<std::uint32_t> select_to_vector(Fn *fn, const Input &in, std::size_t n, std::uint32_t t,
                                            std::uint32_t threshold) {
  std::vector<std::uint32_t> out(n);
  out.resize(fn(in, t, threshold, out));
  return out;
}

inline std::vector<Impl<SelectAosFn>> select_aos_impls() {
  std::vector<Impl<SelectAosFn>> v{{"scalar", select_aos_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512", select_aos_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", select_aos_neon});
#endif
  return v;
}

inline std::vector<Impl<SelectSoaFn>> select_soa_impls() {
  std::vector<Impl<SelectSoaFn>> v{{"scalar", select_soa_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512", select_soa_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", select_soa_neon});
#endif
  return v;
}

// histogram：对每个 j 执行 counts[idx[j]] += 1。要求 idx[j] < counts.size() <= 2^31
// （gather / scatter 把索引当作有符号 32 位数）。
using HistogramFn = void(std::span<const std::uint32_t> idx, std::span<std::uint32_t> counts);
void histogram_scalar(std::span<const std::uint32_t> idx, std::span<std::uint32_t> counts);
// 反例：每 16 个索引做一次 gather、加一、scatter。同一块内有重复索引时结果错误，
// 测试 Ch07.GatherScatterLosesDuplicates 断言这个错误值。不放进任何 impls() 列表。
void histogram_gather_scatter_avx512(std::span<const std::uint32_t> idx,
                                     std::span<std::uint32_t> counts);

// ---- 练习 ----
// histogram_conflict（延伸）：与 histogram_scalar 契约相同，在重复索引上也必须正确。
void histogram_conflict_avx512(std::span<const std::uint32_t> idx, std::span<std::uint32_t> counts);

inline std::vector<Impl<HistogramFn>> histogram_conflict_impls() {
  std::vector<Impl<HistogramFn>> v;
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512cd()) {
    v.push_back({"avx512", histogram_conflict_avx512});
  }
#endif
  return v;
}

// select_aosoa（推荐）：每 16 条记录一组，组内先放 16 个 tag，再放 16 个 value。
// 最后一组不足 16 条时，下标 >= size 的槽位内容不确定，select 不得把它们算作命中。
inline constexpr std::size_t group_size = 16;
struct RecordGroup {
  std::uint32_t tags[group_size];
  std::uint32_t values[group_size];
};
struct AoSoA {
  std::vector<RecordGroup> groups; // groups.size() == ceil(size / 16)
  std::size_t size = 0;            // 记录条数
};
AoSoA to_aosoa(std::span<const Record> rows);

// 契约同 select，输入换成 AoSoA，要求 out.size() >= in.size。
using SelectAosoaFn = std::size_t(const AoSoA &in, std::uint32_t t, std::uint32_t threshold,
                                  std::span<std::uint32_t> out);
std::size_t select_aosoa_scalar(const AoSoA &in, std::uint32_t t, std::uint32_t threshold,
                                std::span<std::uint32_t> out);
std::size_t select_aosoa_avx512(const AoSoA &in, std::uint32_t t, std::uint32_t threshold,
                                std::span<std::uint32_t> out);
std::size_t select_aosoa_neon(const AoSoA &in, std::uint32_t t, std::uint32_t threshold,
                              std::span<std::uint32_t> out);

inline std::vector<Impl<SelectAosoaFn>> select_aosoa_impls() {
  std::vector<Impl<SelectAosoaFn>> v{{"scalar", select_aosoa_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512", select_aosoa_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", select_aosoa_neon});
#endif
  return v;
}
} // namespace simd::ch07
