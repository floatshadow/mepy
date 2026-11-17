#pragma once
// 第 4 章：用寄存器查表完成字符分类。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <cstdint>
#include <initializer_list>
#include <vector>

namespace simd::ch04 {
// ---- 集合定义 ----
// JSON 的六种结构标点 , : [ ] { }。这是所有实现的参考定义，不依赖任何表。
constexpr bool is_structural_scalar(std::uint8_t x) {
  return x == ',' || x == ':' || x == '[' || x == ']' || x == '{' || x == '}';
}

// ---- 表生成器 ----
// 16x16 网格中的一个矩形：行是高 nibble 的集合，列是低 nibble 的集合，均用 16 位集合表示
// （bit k 表示 nibble k 在集合中）。tag 是这个矩形独占的标签位。
struct Rect {
  std::uint16_t rows;
  std::uint16_t cols;
  std::uint8_t tag;
};

constexpr std::uint16_t nibble_set(std::initializer_list<unsigned> ks) {
  std::uint16_t s = 0;
  for (const unsigned k : ks) {
    s = static_cast<std::uint16_t>(s | (1u << k));
  }
  return s;
}

// lo[l] 记录列 l 属于哪些矩形，hi[h] 记录行 h 属于哪些矩形。
struct NibbleTables {
  std::array<std::uint8_t, 16> lo;
  std::array<std::uint8_t, 16> hi;
};

// 不同矩形必须使用不同的标签位。两个矩形共用一位时，查表接受的是
// 行集合之并与列集合之并的乘积，会多出交叉点。
template <std::size_t N> constexpr NibbleTables make_tables(const std::array<Rect, N> &rects) {
  NibbleTables t{};
  for (const Rect &r : rects) {
    for (unsigned k = 0; k < 16; ++k) {
      if ((r.cols >> k) & 1u) {
        t.lo[k] = static_cast<std::uint8_t>(t.lo[k] | r.tag);
      }
      if ((r.rows >> k) & 1u) {
        t.hi[k] = static_cast<std::uint8_t>(t.hi[k] | r.tag);
      }
    }
  }
  return t;
}

// 两次查表：x 命中当且仅当它所在的行与列共享至少一个标签。
constexpr bool lookup(const NibbleTables &t, std::uint8_t x) {
  return (t.lo[x & 0x0F] & t.hi[x >> 4]) != 0;
}

// 穷举 256 个字节，检查两张表接受的集合与 in_set 相同。
template <class Pred> constexpr bool tables_match(const NibbleTables &t, Pred in_set) {
  for (unsigned x = 0; x < 256; ++x) {
    if (lookup(t, static_cast<std::uint8_t>(x)) != in_set(static_cast<std::uint8_t>(x))) {
      return false;
    }
  }
  return true;
}

// 六种标点分成三个矩形：行 2 列 C（','），行 3 列 A（':'），行 {5,7} 列 {B,D}（'[' ']' '{' '}'）。
inline constexpr std::array<Rect, 3> structural_rects{{
    {nibble_set({2}), nibble_set({0xC}), 0x01},
    {nibble_set({3}), nibble_set({0xA}), 0x02},
    {nibble_set({5, 7}), nibble_set({0xB, 0xD}), 0x04},
}};
inline constexpr NibbleTables structural_tables = make_tables(structural_rects);

// 生成器的输出与 4.2 节手推的两张表相同。
static_assert(structural_tables.lo ==
              std::array<std::uint8_t, 16>{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 1, 4, 0, 0});
static_assert(structural_tables.hi ==
              std::array<std::uint8_t, 16>{0, 0, 1, 2, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0});
// 编译期穷举：两次查表与集合定义在全部 256 个字节上一致。
static_assert(tables_match(structural_tables, is_structural_scalar));

// ---- 64 字节块的分类 ----
// 读 p[0..63]，返回位图：bit i 为 1 当且仅当 p[i] 是结构标点。调用者保证 64 个字节可读。
using Block64Fn = std::uint64_t(const std::uint8_t *p);
std::uint64_t structural64_scalar(const std::uint8_t *p);
std::uint64_t structural64_avx512(const std::uint8_t *p);     // 两次查表
std::uint64_t structural64_cmp_avx512(const std::uint8_t *p); // 六次比较后 OR
std::uint64_t structural64_neon(const std::uint8_t *p);
std::uint64_t structural64_cmp_neon(const std::uint8_t *p);

inline std::vector<Impl<Block64Fn>> structural64_impls() {
  std::vector<Impl<Block64Fn>> v{{"scalar", structural64_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", structural64_avx512});
    v.push_back({"avx512_cmp", structural64_cmp_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", structural64_neon});
  v.push_back({"neon_cmp", structural64_cmp_neon});
#endif
  return v;
}

// 统计 in 中结构标点的个数。整块用 structural64 加 popcount，尾部用标量。
using CountFn = std::size_t(Bytes in);
std::size_t count_structural_scalar(Bytes in);
std::size_t count_structural_avx512(Bytes in);
std::size_t count_structural_neon(Bytes in);

inline std::vector<Impl<CountFn>> count_structural_impls() {
  std::vector<Impl<CountFn>> v{{"scalar", count_structural_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", count_structural_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", count_structural_neon});
#endif
  return v;
}

// 对角线集合 {0x00, 0x11, ..., 0xFF}：高 nibble 等于低 nibble。两张表无法表达它（4.7 节），
// 但一次 nibble 提取加一次比较就够了。契约与 structural64 相同。
constexpr bool is_diagonal_scalar(std::uint8_t x) { return (x >> 4) == (x & 0x0F); }
std::uint64_t diagonal64_scalar(const std::uint8_t *p);
std::uint64_t diagonal64_avx512(const std::uint8_t *p);
std::uint64_t diagonal64_neon(const std::uint8_t *p);

inline std::vector<Impl<Block64Fn>> diagonal64_impls() {
  std::vector<Impl<Block64Fn>> v{{"scalar", diagonal64_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", diagonal64_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", diagonal64_neon});
#endif
  return v;
}

// ---- 练习 ----
// whitespace_table（推荐）：JSON 空白 {0x20, 0x09, 0x0A, 0x0D}。契约与 structural64 相同。
std::uint64_t whitespace64_scalar(const std::uint8_t *p);
std::uint64_t whitespace64_avx512(const std::uint8_t *p);
std::uint64_t whitespace64_neon(const std::uint8_t *p);

inline std::vector<Impl<Block64Fn>> whitespace64_impls() {
  std::vector<Impl<Block64Fn>> v{{"scalar", whitespace64_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", whitespace64_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", whitespace64_neon});
#endif
  return v;
}
} // namespace simd::ch04
