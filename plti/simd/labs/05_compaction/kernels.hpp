#pragma once
// 第 5 章：compress、expand 与变长输出。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

namespace simd::ch05 {
// 稳定保留 in[i] >= threshold 的字节，返回保留的个数 k，结果在 out[0..k)。
// 要求 out.size() >= in.size()，out 与 in 相同（原地）或完全不重叠。
// 实现可以把 out[k..in.size()) 当作暂存区写入任意内容，绝不写 out[in.size()..)。
using FilterFn = std::size_t(Bytes in, MutableBytes out, std::uint8_t threshold);
std::size_t filter_bytes_scalar(Bytes in, MutableBytes out, std::uint8_t threshold);
std::size_t filter_bytes_avx512(Bytes in, MutableBytes out, std::uint8_t threshold);
std::size_t filter_bytes_neon(Bytes in, MutableBytes out, std::uint8_t threshold);

// 从输入位置 i、输出位置 j 继续标量 filter，返回最终的 k。要求 j <= i。
// SIMD 实现用它处理尾部：原地调用时 in[i..) 与 out[j..) 部分重叠，
// 不满足 filter_bytes_scalar 的契约，但"写位置不超过读位置"仍然成立。
std::size_t filter_continue(Bytes in, MutableBytes out, std::size_t i, std::size_t j,
                            std::uint8_t threshold);

inline std::vector<Impl<FilterFn>> filter_bytes_impls() {
  std::vector<Impl<FilterFn>> v{{"scalar", filter_bytes_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512vbmi2()) {
    v.push_back({"avx512", filter_bytes_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", filter_bytes_neon});
#endif
  return v;
}

// NEON 软件 compress 的查找表，256 行 x 8 字节 = 2 KiB。第 m 行的前 popcount(m) 项
// 是 m 中置位的位置（升序），其余项为 0xFF。0xFF >= 8，vtbl1_u8 对它输出 0。
using CompressRow = std::array<std::uint8_t, 8>;
constexpr std::array<CompressRow, 256> make_compress_table() {
  std::array<CompressRow, 256> table{};
  for (unsigned m = 0; m < 256; ++m) {
    unsigned k = 0;
    for (unsigned b = 0; b < 8; ++b) {
      if ((m >> b) & 1) {
        table[m][k++] = static_cast<std::uint8_t>(b);
      }
    }
    for (; k < 8; ++k) {
      table[m][k] = 0xFF;
    }
  }
  return table;
}
inline constexpr std::array<CompressRow, 256> compress_table = make_compress_table();

// ---- 练习 ----
// filter_bytes_exact（推荐）：与 filter_bytes 相同的结果，但只写 out[0..k)。
// 要求 out.size() >= k（k 是结果个数），out 与 in 相同或完全不重叠。
// filter_bytes_scalar 逐个写出保留的字节，本身已满足这一契约。
std::size_t filter_bytes_exact_avx512(Bytes in, MutableBytes out, std::uint8_t threshold);
std::size_t filter_bytes_exact_neon(Bytes in, MutableBytes out, std::uint8_t threshold);

inline std::vector<Impl<FilterFn>> filter_bytes_exact_impls() {
  std::vector<Impl<FilterFn>> v{{"scalar", filter_bytes_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512vbmi2()) {
    v.push_back({"avx512", filter_bytes_exact_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", filter_bytes_exact_neon});
#endif
  return v;
}

// expand_bytes（实践）：位图 bitmap 的第 i 位（bitmap[i / 64] 的 bit i % 64）为 1 时
// out[i] = in[r]，r 是位置 i 之前置位的个数；为 0 时 out[i] = 0。返回读取的输入个数。
// 要求 bitmap.size() * 64 >= out.size()，in.size() >= 位图在 [0, out.size()) 中的置位数，
// in 与 out 不重叠。位图中 out.size() 及之后的位被忽略。
using ExpandFn = std::size_t(Bytes in, std::span<const std::uint64_t> bitmap, MutableBytes out);
std::size_t expand_bytes_scalar(Bytes in, std::span<const std::uint64_t> bitmap,
                                MutableBytes out);
std::size_t expand_bytes_avx512(Bytes in, std::span<const std::uint64_t> bitmap,
                                MutableBytes out);
std::size_t expand_bytes_neon(Bytes in, std::span<const std::uint64_t> bitmap,
                              MutableBytes out);

inline std::vector<Impl<ExpandFn>> expand_bytes_impls() {
  std::vector<Impl<ExpandFn>> v{{"scalar", expand_bytes_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512vbmi2()) {
    v.push_back({"avx512", expand_bytes_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", expand_bytes_neon});
#endif
  return v;
}
} // namespace simd::ch05
