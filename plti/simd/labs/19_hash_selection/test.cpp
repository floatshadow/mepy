#include "02_masks/kernels.hpp"
#include "kernels.hpp"
#include "simd/testing.hpp"
#include <array>
#include <climits>
#include <cstring>
#include <random>
#include <string>
#include <unordered_map>

using namespace simd;
using namespace simd::ch19;

namespace {
// 按定义逐字节计算的位图。
std::uint16_t naive_match(const std::uint8_t *control, std::uint8_t tag) {
  std::uint16_t m = 0;
  for (unsigned i = 0; i < 16; ++i) {
    if (control[i] == tag) {
      m = static_cast<std::uint16_t>(m | (1u << i));
    }
  }
  return m;
}

// 随机控制组：约一半满槽（fingerprint 只取 0..15，使同一 fingerprint 在组内重复），
// 其余是空槽与墓碑。
std::array<std::uint8_t, 16> random_group(std::mt19937 &rng) {
  std::array<std::uint8_t, 16> g{};
  for (auto &c : g) {
    const unsigned r = rng() % 8;
    c = r < 4 ? static_cast<std::uint8_t>(rng() % 16) : r < 6 ? kEmpty : kDeleted;
  }
  return g;
}

// 测试用的退化哈希：所有 key 落到第 0 组，fingerprint 都是 5。
std::uint64_t same_hash(std::string_view) { return 5; }
// 去掉低 7 位后全为 1：起始组总是最后一组，迫使探测回绕。
std::uint64_t last_group_hash(std::string_view) { return ~std::uint64_t{0x7F} | 9; }
// 'a' 开头的 key 从第 0 组开始，其余从第 1 组开始。
std::uint64_t split_hash(std::string_view key) { return (key[0] == 'a' ? 0u : 1u) << 7 | 3; }
// 只有 10 位有效：3 位选组、7 位作 fingerprint，大量 key 共享组与 fingerprint。
std::uint64_t weak_hash(std::string_view key) { return hash_key(key) & 0x3FF; }

std::string key_of(unsigned i) { return "key" + std::to_string(i); }
} // namespace

// 19.2 节的例子：位置 0..7 是 12、空、49、墓碑、49、7、空、100，位置 8..15 是空槽。
TEST(Ch19, CandidatesExample) {
  std::array<std::uint8_t, 16> g;
  g.fill(kEmpty);
  const std::uint8_t head[8] = {12, kEmpty, 49, kDeleted, 49, 7, kEmpty, 100};
  std::memcpy(g.data(), head, sizeof head);
  for (const auto &ops : group_ops_impls()) {
    EXPECT_EQ(ops.candidates(g.data(), 49), 0x0014) << ops.name;       // 位置 2、4
    EXPECT_EQ(ops.match_empty(g.data()), 0xFF42) << ops.name;          // 位置 1、6、8..15
    EXPECT_EQ(ops.candidates(g.data(), kDeleted), 0x0008) << ops.name; // 位置 3
  }
}

// 19.1 与 19.3 节引用的 "apple" 的哈希值、fingerprint 与起始组。
TEST(Ch19, HashKeyExample) {
  const std::uint64_t h = hash_key("apple");
  EXPECT_EQ(h, 0xba8e799dceb3bcb1u);
  EXPECT_EQ(h & 0x7F, 49u);
  EXPECT_EQ((h >> 7) & 3, 1u);      // 4 组的表
  EXPECT_EQ((h >> 7) & 1023, 889u); // 1024 组的表
}

TEST(Ch19, CandidatesRandomGroupsAllFingerprints) {
  std::mt19937 rng(0x19);
  for (const auto &ops : group_ops_impls()) {
    for (int trial = 0; trial < 200; ++trial) {
      const auto g = random_group(rng);
      const std::uint16_t empty = naive_match(g.data(), kEmpty);
      const std::uint16_t deleted = naive_match(g.data(), kDeleted);
      EXPECT_EQ(ops.match_empty(g.data()), empty) << ops.name;
      EXPECT_EQ(ops.candidates(g.data(), kEmpty), empty) << ops.name;
      EXPECT_EQ(ops.candidates(g.data(), kDeleted), deleted) << ops.name;
      for (unsigned fp = 0; fp < 128; ++fp) {
        const auto tag = static_cast<std::uint8_t>(fp);
        const std::uint16_t m = ops.candidates(g.data(), tag);
        EXPECT_EQ(m, naive_match(g.data(), tag)) << ops.name << " fp=" << fp;
        // fingerprint 永远不命中空槽与墓碑。
        EXPECT_EQ(m & (empty | deleted), 0) << ops.name << " fp=" << fp;
      }
    }
  }
}

TEST(Ch19, CandidatesSpecialGroups) {
  std::array<std::uint8_t, 16> all_empty, all_deleted, all_full, mixed;
  all_empty.fill(kEmpty);
  all_deleted.fill(kDeleted);
  all_full.fill(127);
  for (unsigned i = 0; i < 16; ++i) {
    mixed[i] = i % 3 == 0 ? kEmpty : i % 3 == 1 ? kDeleted : 0;
  }
  for (const auto &ops : group_ops_impls()) {
    EXPECT_EQ(ops.match_empty(all_empty.data()), 0xFFFF) << ops.name;
    EXPECT_EQ(ops.candidates(all_empty.data(), 0), 0) << ops.name;
    EXPECT_EQ(ops.match_empty(all_deleted.data()), 0) << ops.name;
    EXPECT_EQ(ops.candidates(all_deleted.data(), 127), 0) << ops.name;
    EXPECT_EQ(ops.candidates(all_full.data(), 127), 0xFFFF) << ops.name;
    EXPECT_EQ(ops.match_empty(all_full.data()), 0) << ops.name;
    // lane 0、3、6、9、12、15 是空槽，2、5、8、11、14 的 fingerprint 是 0。
    EXPECT_EQ(ops.match_empty(mixed.data()), 0x9249) << ops.name;
    EXPECT_EQ(ops.candidates(mixed.data(), 0), 0x4924) << ops.name;
  }
}

#if defined(__unix__) || defined(__APPLE__)
// 控制组贴着保护页：读超过 16 字节就会段错误。
TEST(Ch19, GroupGuardPage) {
  test::GuardedBuffer buf;
  std::uint8_t *g = buf.tail(16);
  std::memset(g, kEmpty, 16);
  g[15] = 42;
  for (const auto &ops : group_ops_impls()) {
    EXPECT_EQ(ops.candidates(g, 42), 0x8000) << ops.name;
    EXPECT_EQ(ops.match_empty(g), 0x7FFF) << ops.name;
  }
}
#endif

// 所有 key 的哈希相同：每次查找都要靠完整 key 比较区分候选。
TEST(Ch19, CollidingKeys) {
  for (const auto &ops : group_ops_impls()) {
    Table t(ops, same_hash);
    for (unsigned i = 0; i < 40; ++i) {
      EXPECT_TRUE(t.insert(key_of(i), i)) << ops.name;
    }
    EXPECT_FALSE(t.insert(key_of(7), 700)) << ops.name;
    EXPECT_EQ(t.size(), 40u) << ops.name;
    for (unsigned i = 0; i < 40; ++i) {
      EXPECT_EQ(t.find(key_of(i)), i == 7 ? 700u : i) << ops.name << " i=" << i;
    }
    EXPECT_EQ(t.find("absent"), std::nullopt) << ops.name;
    EXPECT_TRUE(t.invariants_hold()) << ops.name;
  }
}

// 第 0 组全是墓碑时，查找必须越过它找到第 1 组中的 key。
TEST(Ch19, TombstoneChain) {
  for (const auto &ops : group_ops_impls()) {
    Table t(ops, same_hash, 4);
    for (unsigned i = 0; i < 30; ++i) {
      t.insert(key_of(i), i);
    }
    for (unsigned i = 0; i < 16; ++i) {
      EXPECT_TRUE(t.erase(key_of(i))) << ops.name;
    }
    EXPECT_FALSE(t.erase(key_of(3))) << ops.name;
    EXPECT_EQ(t.tombstones(), 16u) << ops.name;
    for (unsigned i = 16; i < 30; ++i) {
      EXPECT_EQ(t.find(key_of(i)), i) << ops.name << " i=" << i;
    }
    for (unsigned i = 0; i < 16; ++i) {
      EXPECT_EQ(t.find(key_of(i)), std::nullopt) << ops.name << " i=" << i;
    }
    // key 20 在第 1 组。插入时第 0 组的墓碑在前，但必须先确认 key 已存在并更新它。
    EXPECT_FALSE(t.insert(key_of(20), 2000)) << ops.name;
    EXPECT_EQ(t.size(), 14u) << ops.name;
    EXPECT_EQ(t.tombstones(), 16u) << ops.name;
    EXPECT_TRUE(t.erase(key_of(20))) << ops.name;
    EXPECT_EQ(t.find(key_of(20)), std::nullopt) << ops.name;
    // 新 key 复用第 0 组的墓碑，不增加 used。
    EXPECT_TRUE(t.insert("new", 1)) << ops.name;
    EXPECT_EQ(t.tombstones(), 16u) << ops.name;
    EXPECT_EQ(t.group_count(), 4u) << ops.name;
    EXPECT_TRUE(t.invariants_hold()) << ops.name;
  }
}

TEST(Ch19, WrapAround) {
  for (const auto &ops : group_ops_impls()) {
    Table t(ops, last_group_hash, 2);
    // 前 16 个 key 占满第 1 组（最后一组），后 4 个回绕到第 0 组。
    for (unsigned i = 0; i < 20; ++i) {
      t.insert(key_of(i), i);
    }
    EXPECT_EQ(t.group_count(), 2u) << ops.name;
    for (unsigned i = 0; i < 20; ++i) {
      EXPECT_EQ(t.find(key_of(i)), i) << ops.name << " i=" << i;
    }
    EXPECT_TRUE(t.erase(key_of(2))) << ops.name;
    EXPECT_EQ(t.find(key_of(18)), 18u) << ops.name;
    EXPECT_EQ(t.find("absent"), std::nullopt) << ops.name;
    EXPECT_TRUE(t.invariants_hold()) << ops.name;
  }
}

// 8 组共 128 槽，上限 112。恰好装到上限时不扩容，查找失败仍然终止。
TEST(Ch19, NearlyFull) {
  for (const auto &ops : group_ops_impls()) {
    Table t(ops, hash_key, 8);
    for (unsigned i = 0; i < 112; ++i) {
      t.insert(key_of(i), i);
    }
    EXPECT_EQ(t.group_count(), 8u) << ops.name;
    EXPECT_TRUE(t.invariants_hold()) << ops.name;
    for (unsigned i = 0; i < 112; ++i) {
      EXPECT_EQ(t.find(key_of(i)), i) << ops.name;
    }
    for (unsigned i = 0; i < 1000; ++i) {
      EXPECT_EQ(t.find("miss" + std::to_string(i)), std::nullopt) << ops.name;
    }
    t.insert(key_of(112), 112);
    EXPECT_EQ(t.group_count(), 32u) << ops.name;
    EXPECT_EQ(t.size(), 113u) << ops.name;
    EXPECT_TRUE(t.invariants_hold()) << ops.name;
  }
}

// 墓碑都在第 1 组，第 0 组的 key 探测不到它们，只能占用空槽，used 因此涨到上限。
// 此时满槽只有 13 个，重建保持 2 组并丢弃全部墓碑。
TEST(Ch19, RebuildDropsTombstones) {
  for (const auto &ops : group_ops_impls()) {
    Table t(ops, split_hash, 2);
    for (unsigned i = 0; i < 15; ++i) {
      t.insert("b" + std::to_string(i), i);
    }
    for (unsigned i = 0; i < 15; ++i) {
      t.erase("b" + std::to_string(i));
    }
    for (unsigned i = 0; i < 13; ++i) {
      t.insert("a" + std::to_string(i), i);
    }
    EXPECT_EQ(t.tombstones(), 15u) << ops.name;
    t.insert("a13", 13);
    EXPECT_EQ(t.group_count(), 2u) << ops.name;
    EXPECT_EQ(t.tombstones(), 0u) << ops.name;
    EXPECT_EQ(t.size(), 14u) << ops.name;
    for (unsigned i = 0; i < 14; ++i) {
      EXPECT_EQ(t.find("a" + std::to_string(i)), i) << ops.name;
    }
    EXPECT_EQ(t.find("b3"), std::nullopt) << ops.name;
    EXPECT_TRUE(t.invariants_hold()) << ops.name;
  }
}

// 反复插入删除同一批 key：新 key 复用墓碑，组数不变。删除后重新插入不产生重复。
TEST(Ch19, ReinsertAfterErase) {
  for (const auto &ops : group_ops_impls()) {
    Table t(ops);
    for (unsigned i = 0; i < 5; ++i) {
      t.insert(key_of(i), i);
    }
    for (unsigned r = 0; r < 200; ++r) {
      const std::string k = "tmp" + std::to_string(r);
      EXPECT_TRUE(t.insert(k, r)) << ops.name;
      EXPECT_TRUE(t.erase(k)) << ops.name;
      EXPECT_TRUE(t.insert(k, r + 1)) << ops.name;
      EXPECT_FALSE(t.insert(k, r + 2)) << ops.name;
      EXPECT_TRUE(t.erase(k)) << ops.name;
      EXPECT_EQ(t.find(k), std::nullopt) << ops.name;
    }
    EXPECT_EQ(t.group_count(), 1u) << ops.name;
    EXPECT_EQ(t.size(), 5u) << ops.name;
    for (unsigned i = 0; i < 5; ++i) {
      EXPECT_EQ(t.find(key_of(i)), i) << ops.name;
    }
    EXPECT_TRUE(t.invariants_hold()) << ops.name;
  }
}

using RefMap = std::unordered_map<std::string, std::uint64_t>;
std::optional<std::uint64_t> ref_find(const RefMap &ref, const std::string &k) {
  const auto it = ref.find(k);
  if (it == ref.end()) {
    return std::nullopt;
  }
  return it->second;
}

// 与 std::unordered_map 对照的随机操作序列。key 取自 1500 个候选，插入、删除与查找混合。
void random_ops(const GroupOps &ops, HashFn *hash, unsigned steps, std::uint32_t seed) {
  std::mt19937 rng(seed);
  Table t(ops, hash);
  RefMap ref;
  for (unsigned step = 0; step < steps; ++step) {
    const std::string k = key_of(rng() % 1500);
    const unsigned op = rng() % 4;
    if (op < 2) {
      const std::uint64_t v = rng();
      EXPECT_EQ(t.insert(k, v), ref.find(k) == ref.end()) << ops.name << " step=" << step;
      ref[k] = v;
    } else if (op == 2) {
      EXPECT_EQ(t.erase(k), ref.erase(k) == 1) << ops.name << " step=" << step;
    } else {
      EXPECT_EQ(t.find(k), ref_find(ref, k)) << ops.name << " step=" << step;
    }
    ASSERT_EQ(t.size(), ref.size()) << ops.name << " step=" << step;
    if (step % 1000 == 999) {
      ASSERT_TRUE(t.invariants_hold()) << ops.name << " step=" << step;
    }
  }
  for (unsigned i = 0; i < 1500; ++i) {
    EXPECT_EQ(t.find(key_of(i)), ref_find(ref, key_of(i))) << ops.name << " i=" << i;
  }
}

TEST(Ch19, RandomOpsAgainstUnorderedMap) {
  for (const auto &ops : group_ops_impls()) {
    random_ops(ops, hash_key, 10000, 0x1901);
  }
}

TEST(Ch19, RandomOpsWeakHash) {
  for (const auto &ops : group_ops_impls()) {
    random_ops(ops, weak_hash, 10000, 0x1902);
  }
}

// ---- selection vector ----
namespace {
std::vector<std::uint32_t> naive_select(std::span<const std::int32_t> col, std::int32_t bound) {
  std::vector<std::uint32_t> r;
  for (std::size_t i = 0; i < col.size(); ++i) {
    if (col[i] < bound) {
      r.push_back(static_cast<std::uint32_t>(i));
    }
  }
  return r;
}

// 值在 [0, 1000) 中均匀分布。bound 取 0、10、100、500、1000 时选择率约为 0%、1%、10%、50%、100%。
std::vector<std::int32_t> random_column(std::size_t n, std::uint32_t seed) {
  std::mt19937 rng(seed);
  std::vector<std::int32_t> v(n);
  for (auto &x : v) {
    x = static_cast<std::int32_t>(rng() % 1000);
  }
  return v;
}

const std::size_t lengths[] = {0, 1, 15, 16, 17, 63, 64, 65, 100, 1000, 4099};
const std::int32_t bounds[] = {0, 10, 100, 500, 1000};
const Representation reps[] = {Representation::bitmap, Representation::indices,
                               Representation::values};

void expect_selection(const Selection &s, Representation rep, std::span<const std::int32_t> col,
                      const std::vector<std::uint32_t> &expected, const std::string &where) {
  const std::size_t n = col.size();
  switch (rep) {
  case Representation::bitmap: {
    ASSERT_EQ(s.bitmap.size(), (n + 63) / 64) << where;
    // 用第 2 章的 emit_positions 把位图转回行号，第 n 位及之后若被置位也会出现在这里。
    std::vector<std::size_t> pos(s.bitmap.size() * 64);
    std::size_t k = 0;
    for (std::size_t w = 0; w < s.bitmap.size(); ++w) {
      k += ch02::emit_positions(s.bitmap[w], 64 * w, pos.data() + k);
    }
    pos.resize(k);
    EXPECT_EQ(pos, std::vector<std::size_t>(expected.begin(), expected.end())) << where;
    EXPECT_TRUE(s.indices.empty() && s.values.empty()) << where;
    break;
  }
  case Representation::indices:
    EXPECT_EQ(s.indices, expected) << where;
    EXPECT_TRUE(s.bitmap.empty() && s.values.empty()) << where;
    break;
  case Representation::values: {
    std::vector<std::int32_t> v;
    for (const auto i : expected) {
      v.push_back(col[i]);
    }
    EXPECT_EQ(s.values, v) << where;
    EXPECT_TRUE(s.bitmap.empty() && s.indices.empty()) << where;
    break;
  }
  }
}
} // namespace

// 19.4 节的例子：{7, 2, 9, 1, 5, 3} 中小于 5 的是第 1、3、5 行。
TEST(Ch19, SelectLtExample) {
  const std::vector<std::int32_t> col = {7, 2, 9, 1, 5, 3};
  for (const auto &impl : select_lt_impls()) {
    EXPECT_EQ(impl.fn(col, 5, Representation::bitmap).bitmap,
              (std::vector<std::uint64_t>{0x2A})) << impl.name;
    EXPECT_EQ(impl.fn(col, 5, Representation::indices).indices,
              (std::vector<std::uint32_t>{1, 3, 5})) << impl.name;
    EXPECT_EQ(impl.fn(col, 5, Representation::values).values,
              (std::vector<std::int32_t>{2, 1, 3})) << impl.name;
  }
}

TEST(Ch19, SelectLtRepresentations) {
  for (const auto &impl : select_lt_impls()) {
    for (const auto n : lengths) {
      const auto col = random_column(n, static_cast<std::uint32_t>(n));
      for (const auto bound : bounds) {
        const auto expected = naive_select(col, bound);
        for (const auto rep : reps) {
          const std::string where = std::string(impl.name) + " n=" + std::to_string(n) +
                                    " bound=" + std::to_string(bound) +
                                    " rep=" + std::to_string(static_cast<int>(rep));
          expect_selection(impl.fn(col, bound, rep), rep, col, expected, where);
        }
      }
    }
  }
}

// 有符号比较：INT_MIN 与 -1 小于 0，按无符号比较则会被排除。
TEST(Ch19, SelectLtSigned) {
  std::vector<std::int32_t> col(40);
  for (std::size_t i = 0; i < col.size(); ++i) {
    const std::int32_t pattern[] = {INT_MIN, -1, 0, 1, INT_MAX};
    col[i] = pattern[i % 5];
  }
  for (const auto &impl : select_lt_impls()) {
    for (const auto bound : {INT_MIN, 0, INT_MAX}) {
      for (const auto rep : reps) {
        expect_selection(impl.fn(col, bound, rep), rep, col, naive_select(col, bound),
                         std::string(impl.name) + " bound=" + std::to_string(bound));
      }
    }
  }
}

// ---- 练习 ----
TEST(Ch19Exercise, SumWhereLt) {
  test::exercise([] {
    for (const auto &impl : sum_where_lt_impls()) {
      for (const auto n : lengths) {
        const auto col = random_column(n, static_cast<std::uint32_t>(n) + 1);
        std::mt19937 rng(static_cast<std::uint32_t>(n));
        std::vector<std::int32_t> payload(n);
        for (auto &x : payload) {
          x = static_cast<std::int32_t>(rng()); // 全范围，int32 累加会溢出
        }
        for (const auto bound : bounds) {
          std::int64_t expected = 0;
          for (const auto i : naive_select(col, bound)) {
            expected += payload[i];
          }
          for (const auto rep : reps) {
            EXPECT_EQ(impl.fn(col, payload, bound, rep), expected)
                << impl.name << " n=" << n << " bound=" << bound
                << " rep=" << static_cast<int>(rep);
          }
        }
      }
    }
  });
}

// 查找不存在的 key 时，每个候选都是假阳性。期望候选数约为访问到的满槽数 / 128。
TEST(Ch19Exercise, ProbeStats) {
  test::exercise([] {
    Table t;
    for (unsigned i = 0; i < 10000; ++i) {
      t.insert(key_of(i), i);
    }
    ProbeStats miss;
    for (unsigned i = 0; i < 20000; ++i) {
      EXPECT_EQ(t.find_counted("miss" + std::to_string(i), miss), std::nullopt);
    }
    EXPECT_GE(miss.groups, 20000u);
    EXPECT_EQ(miss.key_compares, miss.candidates);
    EXPECT_LE(miss.full_slots, miss.groups * 16);
    const double ratio = 128.0 * static_cast<double>(miss.candidates) /
                         static_cast<double>(miss.full_slots);
    EXPECT_GT(ratio, 0.85);
    EXPECT_LT(ratio, 1.15);

    for (unsigned i = 0; i < 1000; ++i) {
      ProbeStats hit;
      EXPECT_EQ(t.find_counted(key_of(i), hit), i);
      EXPECT_GE(hit.key_compares, 1u);
      EXPECT_LE(hit.key_compares, hit.candidates);
      EXPECT_GE(hit.groups, 1u);
    }
  });
}
