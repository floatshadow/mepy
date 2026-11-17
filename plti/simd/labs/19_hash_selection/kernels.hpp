#pragma once
// 第 19 章：哈希元数据与 selection。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace simd::ch19 {
// ---- 19.1、19.2 控制字节与组内候选 ----
// 控制字节：0..127 是满槽的 fingerprint，kEmpty 是空槽，kDeleted 是墓碑。
// 三类的最高位分别是 0、1、1，fingerprint 因此永远不等于 kEmpty 或 kDeleted。
inline constexpr std::uint8_t kEmpty = 0x80;
inline constexpr std::uint8_t kDeleted = 0xFE;
inline constexpr std::size_t kGroupWidth = 16;

// control 指向一组 16 个可读字节。返回 bit i = (control[i] == tag)。
// 查找时 tag 是 fingerprint（0..127），插入时也用 kDeleted 找墓碑。
using CandidatesFn = std::uint16_t(const std::uint8_t *control, std::uint8_t tag);
std::uint16_t candidates_scalar(const std::uint8_t *control, std::uint8_t tag);
std::uint16_t candidates_sse2(const std::uint8_t *control, std::uint8_t tag);
std::uint16_t candidates_avx512vl(const std::uint8_t *control, std::uint8_t tag);
std::uint16_t candidates_neon(const std::uint8_t *control, std::uint8_t tag);

// control 指向一组 16 个可读字节。返回 bit i = (control[i] == kEmpty)。
using MatchEmptyFn = std::uint16_t(const std::uint8_t *control);
std::uint16_t match_empty_scalar(const std::uint8_t *control);
std::uint16_t match_empty_sse2(const std::uint8_t *control);
std::uint16_t match_empty_avx512vl(const std::uint8_t *control);
std::uint16_t match_empty_neon(const std::uint8_t *control);

// 哈希表只通过这两个函数指针读控制字节，测试因此可以让同一张表换用每个后端。
struct GroupOps {
  std::string_view name;
  CandidatesFn *candidates;
  MatchEmptyFn *match_empty;
};

inline std::vector<GroupOps> group_ops_impls() {
  std::vector<GroupOps> v{{"scalar", candidates_scalar, match_empty_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  // SSE2 是 x86-64 的基线，不需要运行时检测。
  v.push_back({"sse2", candidates_sse2, match_empty_sse2});
  if (cpu::avx512vl()) {
    v.push_back({"avx512vl", candidates_avx512vl, match_empty_avx512vl});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", candidates_neon, match_empty_neon});
#endif
  return v;
}

// ---- 19.3 简化的哈希表 ----
using HashFn = std::uint64_t(std::string_view key);
// 教学用哈希：FNV-1a 64 后接 splitmix64 的终结混合。固定、可复现，不抵抗刻意构造的碰撞。
std::uint64_t hash_key(std::string_view key);

// probe_stats 练习的计数器。find_counted 只累加，不清零。
struct ProbeStats {
  std::size_t groups = 0;       // 访问的组数
  std::size_t full_slots = 0;   // 访问的组中满槽的总数
  std::size_t candidates = 0;   // fingerprint 命中的槽数
  std::size_t key_compares = 0; // 完整 key 比较的次数
};

// 16 槽一组、组数为 2 的幂、按组线性探测并回绕的哈希表。
// 不变量：满槽 s 位于其 key 探测序列的第 j 组时，序列的前 j 组都没有 kEmpty。
class Table {
public:
  explicit Table(GroupOps ops = {"scalar", candidates_scalar, match_empty_scalar},
                 HashFn *hash = hash_key, std::size_t groups = 1);

  std::optional<std::uint64_t> find(std::string_view key) const;
  // key 不存在时插入并返回 true；已存在时更新 value 并返回 false。
  bool insert(std::string_view key, std::uint64_t value);
  // key 存在时把它的槽改成墓碑并返回 true。
  bool erase(std::string_view key);

  std::size_t size() const { return size_; }
  std::size_t group_count() const { return groups_; }
  std::size_t tombstones() const { return used_ - size_; }
  // 逐槽检查上面的不变量、控制字节与计数，供测试使用。
  bool invariants_hold() const;

  // ---- 练习 probe_stats（实践）：与 find 结果相同，并把本次查找的计数加到 stats。
  std::optional<std::uint64_t> find_counted(std::string_view key, ProbeStats &stats) const;

private:
  struct Slot {
    std::string key;
    std::uint64_t value = 0;
  };
  static constexpr std::size_t npos = ~std::size_t{0};

  // 低 7 位作 fingerprint，其余 57 位按组数取模选起始组。
  static std::uint8_t fingerprint_of(std::uint64_t h) {
    return static_cast<std::uint8_t>(h & 0x7F);
  }
  std::size_t start_group(std::uint64_t h) const { return (h >> 7) & (groups_ - 1); }
  std::size_t next_group(std::size_t g) const { return (g + 1) & (groups_ - 1); }
  const std::uint8_t *group(std::size_t g) const { return control_.data() + g * kGroupWidth; }
  std::size_t max_used() const { return groups_ * kGroupWidth * 7 / 8; }
  std::size_t find_slot(std::string_view key) const;
  void place_fresh(std::uint64_t h, Slot &&slot);
  void rebuild(std::size_t groups);

  GroupOps ops_;
  HashFn *hash_;
  std::size_t groups_;
  std::size_t size_ = 0; // 满槽数
  std::size_t used_ = 0; // 满槽数 + 墓碑数
  std::vector<std::uint8_t> control_;
  std::vector<Slot> slots_;
};

// ---- 19.4 selection vector ----
enum class Representation { bitmap, indices, values };

// 只有 rep 对应的字段被填写，其余两个为空。
struct Selection {
  // bitmap[i / 64] 的 bit i % 64 为 1 表示第 i 行被选中。共 ceil(n / 64) 个字，第 n 位及之后为 0。
  std::vector<std::uint64_t> bitmap;
  // 被选行号，递增。
  std::vector<std::uint32_t> indices;
  // 被选行的值，按行号顺序压缩存放。
  std::vector<std::int32_t> values;
};

// 选出 column[i] < bound 的行（有符号比较），按 rep 输出。要求 column.size() < 2^32。
using SelectFn = Selection(std::span<const std::int32_t> column, std::int32_t bound,
                           Representation rep);
Selection select_lt_scalar(std::span<const std::int32_t> column, std::int32_t bound,
                           Representation rep);
Selection select_lt_avx512(std::span<const std::int32_t> column, std::int32_t bound,
                           Representation rep);
// 从第 i 行处理到末尾：bitmap 置位，indices / values 追加。bitmap 必须已有 ceil(n / 64) 个字。
void select_lt_from(std::span<const std::int32_t> column, std::int32_t bound, Representation rep,
                    std::size_t i, Selection &out);

inline std::vector<Impl<SelectFn>> select_lt_impls() {
  std::vector<Impl<SelectFn>> v{{"scalar", select_lt_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512", select_lt_avx512});
  }
#endif
  return v;
}

// ---- 练习 ----
// selection_vectors（推荐）：返回 column[i] < bound 的行上 payload[i] 之和，中间结果按 rep 表示。
// bitmap 与 indices 先生成选择结果再由消费者读 payload；values 在过滤时直接把选中行的
// payload 压缩到连续数组，消费者只读这个数组。要求 payload.size() == column.size()。
using SumWhereFn = std::int64_t(std::span<const std::int32_t> column,
                                std::span<const std::int32_t> payload, std::int32_t bound,
                                Representation rep);
std::int64_t sum_where_lt_scalar(std::span<const std::int32_t> column,
                                 std::span<const std::int32_t> payload, std::int32_t bound,
                                 Representation rep);
std::int64_t sum_where_lt_avx512(std::span<const std::int32_t> column,
                                 std::span<const std::int32_t> payload, std::int32_t bound,
                                 Representation rep);
std::int64_t sum_where_lt_neon(std::span<const std::int32_t> column,
                               std::span<const std::int32_t> payload, std::int32_t bound,
                               Representation rep);

inline std::vector<Impl<SumWhereFn>> sum_where_lt_impls() {
  std::vector<Impl<SumWhereFn>> v{{"scalar", sum_where_lt_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  if (cpu::avx512f()) {
    v.push_back({"avx512", sum_where_lt_avx512});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", sum_where_lt_neon});
#endif
  return v;
}
} // namespace simd::ch19
