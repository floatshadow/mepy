#pragma once
// 第 20 章：集合交集、位图与排序网络。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

namespace simd::ch20 {
// ---- 有序集合交集 ----
// 集合用严格递增的 uint32 数组表示。
using Set = std::span<const std::uint32_t>;

// 把 a 与 b 的交集按递增顺序写入 out[0..k)，返回 k。
// 要求 a、b 严格递增，out.size() >= min(a.size(), b.size())，out 与 a、b 不重叠。
// 实现可以把 out[k..out.size()) 当作暂存区写入任意内容，绝不写 out[out.size()..)。
using IntersectFn = std::size_t(Set a, Set b, std::span<std::uint32_t> out);
std::size_t intersect_merge(Set a, Set b, std::span<std::uint32_t> out);
std::size_t intersect_galloping(Set a, Set b, std::span<std::uint32_t> out);
std::size_t intersect_block_avx512vl(Set a, Set b, std::span<std::uint32_t> out);
std::size_t intersect_block_neon(Set a, Set b, std::span<std::uint32_t> out);

// 从 a[i..)、b[j..) 继续标量合并，结果接着写到 out[k..)，返回最终的 k。
// 块比较实现用它处理尾部。
std::size_t merge_continue(Set a, Set b, std::size_t i, std::size_t j,
                           std::span<std::uint32_t> out, std::size_t k);

// 本机可用的块比较实现；没有原生实现时退回标量合并。
inline IntersectFn *intersect_block_best() {
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512vl()) {
    return intersect_block_avx512vl;
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  return intersect_block_neon;
#endif
  return intersect_merge;
}

// 长度比 large / small 超过 gallop_ratio 时用 galloping，否则用块比较。
// 阈值来自本机测量（README 20.5 节）。
inline constexpr std::size_t gallop_ratio = 48;
inline std::size_t intersect_adaptive(Set a, Set b, std::span<std::uint32_t> out) {
  static IntersectFn *const block = intersect_block_best();
  const std::size_t small = std::min(a.size(), b.size());
  const std::size_t large = std::max(a.size(), b.size());
  if (large > small * gallop_ratio) {
    return intersect_galloping(a, b, out);
  }
  return block(a, b, out);
}

inline std::vector<Impl<IntersectFn>> intersect_impls() {
  std::vector<Impl<IntersectFn>> v{{"merge", intersect_merge},
                                   {"galloping", intersect_galloping}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  // cpu::avx512vl() 同时检查 F、BW、VL。本实现只需要 F 与 VL，多查 BW 只会更保守。
  if (cpu::avx512vl()) {
    v.push_back({"block_avx512vl", intersect_block_avx512vl});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"block_neon", intersect_block_neon});
#endif
  v.push_back({"adaptive", intersect_adaptive});
  return v;
}

// NEON 软件 compress 的查找表，16 行 x 16 字节。第 m 行把 m 中置位的 32 位 lane
// 按升序排到前面：lane l 占字节 4l..4l+3。其余字节为 0xFF，vqtbl1q_u8 对 >= 16 的
// 索引输出 0，x86 的 pshufb 对最高位为 1 的索引也输出 0，同一张表两边都能用。
using ByteRow = std::array<std::uint8_t, 16>;
constexpr std::array<ByteRow, 16> make_compress4_table() {
  std::array<ByteRow, 16> table{};
  for (unsigned m = 0; m < 16; ++m) {
    unsigned k = 0;
    for (unsigned l = 0; l < 4; ++l) {
      if ((m >> l) & 1) {
        for (unsigned b = 0; b < 4; ++b) {
          table[m][4 * k + b] = static_cast<std::uint8_t>(4 * l + b);
        }
        ++k;
      }
    }
    for (unsigned q = 4 * k; q < 16; ++q) {
      table[m][q] = 0xFF;
    }
  }
  return table;
}
inline constexpr std::array<ByteRow, 16> compress4_table = make_compress4_table();

// ---- 位图 ----
// 返回 popcount(a & b)，即两个位图所表示集合的交集大小。要求 a.size() == b.size()。
using AndCountFn = std::uint64_t(std::span<const std::uint64_t> a,
                                 std::span<const std::uint64_t> b);
std::uint64_t bitset_and_count_scalar(std::span<const std::uint64_t> a,
                                      std::span<const std::uint64_t> b);
std::uint64_t bitset_and_count_avx512(std::span<const std::uint64_t> a,
                                      std::span<const std::uint64_t> b);
std::uint64_t bitset_and_count_neon(std::span<const std::uint64_t> a,
                                    std::span<const std::uint64_t> b);

inline std::vector<Impl<AndCountFn>> bitset_and_count_impls() {
  std::vector<Impl<AndCountFn>> v{{"scalar", bitset_and_count_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512vpopcntdq()) {
    v.push_back({"avx512", bitset_and_count_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", bitset_and_count_neon});
#endif
  return v;
}

// ---- 8 元素排序网络 ----
// 一次 compare-exchange：把较小值放到位置 lo，较大值放到位置 hi。
struct CompareExchange {
  std::uint8_t lo, hi;
};
// Batcher 奇偶归并排序在 n = 8 时的网络：19 个 compare-exchange，深度 6。
// 19 也是 8 输入排序网络比较次数的已知下界，所以这个网络在比较次数上最优。
inline constexpr std::array<CompareExchange, 19> sort8_network = {{
    {0, 1}, {2, 3}, {4, 5}, {6, 7}, // 第 1 层
    {0, 2}, {1, 3}, {4, 6}, {5, 7}, // 第 2 层
    {1, 2}, {5, 6},                 // 第 3 层
    {0, 4}, {1, 5}, {2, 6}, {3, 7}, // 第 4 层
    {2, 4}, {3, 5},                 // 第 5 层
    {1, 2}, {3, 4}, {5, 6},         // 第 6 层
}};

// 按 sort8_network 把 v 排成升序。
void sort8_scalar(std::array<std::uint32_t, 8> &v);

// 列排序：rows 是 8 行、每行 width 个元素的矩阵，第 r 行是 rows[r * width .. (r + 1) * width)。
// 把每一列（rows[c], rows[width + c], ..., rows[7 * width + c]）原地排成升序。
// 要求 rows.size() == 8 * width。
using Sort8ColumnsFn = void(std::span<std::uint32_t> rows, std::size_t width);
void sort8_columns_scalar(std::span<std::uint32_t> rows, std::size_t width);
void sort8_columns_avx512(std::span<std::uint32_t> rows, std::size_t width);
void sort8_columns_neon(std::span<std::uint32_t> rows, std::size_t width);

// 从第 c 列开始逐列用 sort8_scalar 排序，原生实现用它处理尾部的列。
void sort8_columns_from(std::span<std::uint32_t> rows, std::size_t width, std::size_t c);

inline std::vector<Impl<Sort8ColumnsFn>> sort8_columns_impls() {
  std::vector<Impl<Sort8ColumnsFn>> v{{"scalar", sort8_columns_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512", sort8_columns_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", sort8_columns_neon});
#endif
  return v;
}

// ---- 练习 ----
// sort8_kv（推荐）：keys 与 values 是两个同形的 8 x width 矩阵，布局同 sort8_columns。
// 按 keys 把每一列排成升序，values 中同一位置的元素跟随 key 移动。
// 用 sort8_network，pair (lo, hi) 在 key[hi] < key[lo] 时交换两行的 key 与 value。
// 要求 keys.size() == values.size() == 8 * width。
using Sort8KvFn = void(std::span<std::uint32_t> keys, std::span<std::uint32_t> values,
                       std::size_t width);
void sort8_kv_scalar(std::span<std::uint32_t> keys, std::span<std::uint32_t> values,
                     std::size_t width);
void sort8_kv_avx512(std::span<std::uint32_t> keys, std::span<std::uint32_t> values,
                     std::size_t width);
void sort8_kv_neon(std::span<std::uint32_t> keys, std::span<std::uint32_t> values,
                   std::size_t width);

inline std::vector<Impl<Sort8KvFn>> sort8_kv_impls() {
  std::vector<Impl<Sort8KvFn>> v{{"scalar", sort8_kv_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512", sort8_kv_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", sort8_kv_neon});
#endif
  return v;
}
} // namespace simd::ch20
