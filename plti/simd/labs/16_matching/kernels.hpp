#pragma once
// 第 16 章：子串与多模式匹配。
#include "02_masks/kernels.hpp"
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <span>
#include <string_view>
#include <utility>
#include <vector>

namespace simd::ch16 {
// ---- 契约 ----
// 返回 pattern 在 text 中所有匹配的起点 i（text[i..i+m) == pattern），递增，保留重叠。
// 合法起点满足 i + m <= n。m = 0 时返回 0..n 全部 n+1 个位置，m > n 时返回空。
// 实现只读 text[0..n) 与 pattern[0..m)。
using FindAllFn = std::vector<std::size_t>(Bytes text, Bytes pattern);
// 朴素参考：逐个起点逐字节比较。
std::vector<std::size_t> find_all_scalar(Bytes text, Bytes pattern);
// 两位置预筛选 + 验证，偏移 a = 0、b = m - 1。AVX-512BW 每块 64 个起点，NEON 每块 16 个。
std::vector<std::size_t> find_all_avx512(Bytes text, Bytes pattern);
std::vector<std::size_t> find_all_neon(Bytes text, Bytes pattern);

// 位并行 Shift-And。前置条件：m <= 64。契约其余部分同上。
std::vector<std::size_t> find_all_shift_and(Bytes text, Bytes pattern);

// 上面两个标量算法的追加形式：把每个匹配起点加上 base 后追加到 out。
// 原生实现用它们处理尾部和回退，结果直接写进同一个 out，不经过临时 vector。
void find_all_scalar_into(Bytes text, Bytes pattern, std::size_t base,
                          std::vector<std::size_t> &out);
void shift_and_into(Bytes text, Bytes pattern, std::size_t base, std::vector<std::size_t> &out);

inline std::vector<Impl<FindAllFn>> find_all_impls() {
  std::vector<Impl<FindAllFn>> v{{"scalar", find_all_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512bw()) {
    v.push_back({"avx512", find_all_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", find_all_neon});
#endif
  return v;
}

// ---- 预筛选的共用部分 ----
// 统计满足 text[i+a] == p[a] 且 text[i+b] == p[b] 的合法起点个数，即预筛选的候选数。
// 前置条件：1 <= m，a < m，b < m。m > n 时返回 0。
std::size_t prefilter_candidates(Bytes text, Bytes pattern, std::size_t a, std::size_t b);

// 候选密度阈值。每个候选的验证代价折算为 m + 16 字节：m 是 memcmp 至多比较的字节数，
// 16 是我们为一次调用与一次分支的固定开销选的折算值。预筛选扫描了 scanned 个起点之后，
// 若累计代价超过 4 * scanned + 4096，剩余文本改用 Shift-And。m > 64 时没有回退。
inline bool should_fallback(std::size_t candidates, std::size_t m, std::size_t scanned) {
  return m <= 64 && candidates * (m + 16) > 4 * scanned + 4096;
}

// ---- 测试与基准用的输入 ----
// 固定种子的类英文文本：从 64 个常用词中随机取词，以空格、逗号、句号和换行分隔。
std::vector<std::uint8_t> english_like_text(std::size_t n, std::uint32_t seed = 0x51ad);

// 英文文本中字节的近似频率，单位千分之一。只列空格与小写字母，其余字节记为 0。
inline constexpr std::array<std::uint8_t, 256> english_frequency = [] {
  std::array<std::uint8_t, 256> f{};
  constexpr std::string_view order = " etaoinshrdlcumwfgypbvkjxqz";
  constexpr std::uint8_t per_mille[] = {182, 102, 75, 65, 62, 57, 57, 53, 50, 50, 34, 33, 22, 22,
                                        20,  19,  18, 16, 16, 15, 12, 8,  6,  1,  1,  1,  1};
  for (std::size_t k = 0; k < order.size(); ++k) {
    f[static_cast<std::uint8_t>(order[k])] = per_mille[k];
  }
  return f;
}();

// ---- 练习 ----
// multi_pattern（推荐）：在 text 中查找 patterns 中每个模式的全部匹配（保留重叠）。
// 前置条件：1 <= patterns.size() <= 4，每个模式长度 1..16。
// 结果按 (offset, pattern) 递增排序，pattern 是模式在 patterns 中的下标。
struct Match {
  std::size_t offset;
  std::size_t pattern;
  friend auto operator<=>(const Match &, const Match &) = default;
};
using MultiFindFn = std::vector<Match>(Bytes text, std::span<const Bytes> patterns);
// 参考版本：逐个模式调用 find_all_scalar，再合并排序。
std::vector<Match> multi_find_scalar(Bytes text, std::span<const Bytes> patterns);
// 共享扫描版本：每块文本只读一遍，在同一块上计算各模式的两位置预筛选。
std::vector<Match> multi_find_native(Bytes text, std::span<const Bytes> patterns);

// rare_byte_offsets（实践）：按 english_frequency 选出 pattern 中频率最低的两个位置 a < b。
// 频率相同时取较小的下标。m = 1 时返回 (0, 0)。前置条件：m >= 1。
std::pair<std::size_t, std::size_t> rare_byte_offsets(Bytes pattern);
} // namespace simd::ch16
