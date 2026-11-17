#include "kernels.hpp"
#include <bit>
#include <unordered_set>

namespace simd::ch19 {
namespace {
std::size_t lowest(std::uint16_t m) { return static_cast<std::size_t>(std::countr_zero(m)); }
std::uint16_t clear_lowest(std::uint16_t m) { return static_cast<std::uint16_t>(m & (m - 1)); }
} // namespace

Table::Table(GroupOps ops, HashFn *hash, std::size_t groups)
    : ops_(ops), hash_(hash), groups_(groups), control_(groups * kGroupWidth, kEmpty),
      slots_(groups * kGroupWidth) {
  if (groups == 0 || !std::has_single_bit(groups)) {
    throw std::invalid_argument("组数必须是 2 的幂");
  }
}

// 返回 key 所在的槽号，不存在时返回 npos。
std::size_t Table::find_slot(std::string_view key) const {
  const std::uint64_t h = hash_(key);
  const std::uint8_t fp = fingerprint_of(h);
  std::size_t g = start_group(h);
  for (std::size_t step = 0; step < groups_; ++step) {
    const std::uint8_t *ctrl = group(g);
    // fingerprint 相同只是候选，完整比较 key 才能确认。
    for (std::uint16_t m = ops_.candidates(ctrl, fp); m != 0; m = clear_lowest(m)) {
      const std::size_t s = g * kGroupWidth + lowest(m);
      if (slots_[s].key == key) {
        return s;
      }
    }
    // 本组有空槽且未命中：插入沿同一序列走，key 若存在不会越过这个空槽。
    if (ops_.match_empty(ctrl) != 0) {
      return npos;
    }
    g = next_group(g);
  }
  return npos;
}

std::optional<std::uint64_t> Table::find(std::string_view key) const {
  const std::size_t s = find_slot(key);
  if (s == npos) {
    return std::nullopt;
  }
  return slots_[s].value;
}

bool Table::insert(std::string_view key, std::uint64_t value) {
  const std::uint64_t h = hash_(key);
  const std::uint8_t fp = fingerprint_of(h);
  std::size_t tomb = npos; // 探测路径上的首个墓碑
  std::size_t g = start_group(h);
  for (std::size_t step = 0; step < groups_; ++step) {
    const std::uint8_t *ctrl = group(g);
    for (std::uint16_t m = ops_.candidates(ctrl, fp); m != 0; m = clear_lowest(m)) {
      const std::size_t s = g * kGroupWidth + lowest(m);
      if (slots_[s].key == key) {
        slots_[s].value = value;
        return false;
      }
    }
    // 只记住墓碑，不在这里写入：同一个 key 可能还在后面的组里。
    if (tomb == npos) {
      if (const std::uint16_t d = ops_.candidates(ctrl, kDeleted); d != 0) {
        tomb = g * kGroupWidth + lowest(d);
      }
    }
    if (const std::uint16_t e = ops_.match_empty(ctrl); e != 0) {
      // 到达空槽才确认 key 不存在。优先复用墓碑，它不增加 used_。
      std::size_t s = tomb;
      if (s == npos) {
        if (used_ + 1 > max_used()) {
          std::size_t groups = groups_;
          // 重建后满槽数不超过上限的一半。墓碑多而满槽少时组数不变，只清掉墓碑。
          while ((size_ + 1) * 2 > groups * kGroupWidth * 7 / 8) {
            groups *= 2;
          }
          rebuild(groups);
          place_fresh(h, Slot{std::string(key), value});
          return true;
        }
        s = g * kGroupWidth + lowest(e);
        ++used_;
      }
      control_[s] = fp;
      slots_[s] = Slot{std::string(key), value};
      ++size_;
      return true;
    }
    g = next_group(g);
  }
  // used_ <= max_used() < 容量，表中总有空槽，探测一圈之内必然停下。
  throw std::logic_error("探测一圈没有遇到空槽");
}

bool Table::erase(std::string_view key) {
  const std::size_t s = find_slot(key);
  if (s == npos) {
    return false;
  }
  // 不能写回 kEmpty：别的 key 可能沿探测序列越过了这一组。
  control_[s] = kDeleted;
  slots_[s] = Slot{};
  --size_;
  return true;
}

// 把已知不在表中的 key 放进探测路径上的第一个空槽。只在没有墓碑的新表上调用。
void Table::place_fresh(std::uint64_t h, Slot &&slot) {
  std::size_t g = start_group(h);
  std::uint16_t e = ops_.match_empty(group(g));
  while (e == 0) {
    g = next_group(g);
    e = ops_.match_empty(group(g));
  }
  const std::size_t s = g * kGroupWidth + lowest(e);
  control_[s] = fingerprint_of(h);
  slots_[s] = std::move(slot);
  ++size_;
  ++used_;
}

void Table::rebuild(std::size_t groups) {
  std::vector<std::uint8_t> old_control(groups * kGroupWidth, kEmpty);
  std::vector<Slot> old_slots(groups * kGroupWidth);
  old_control.swap(control_);
  old_slots.swap(slots_);
  groups_ = groups;
  size_ = 0;
  used_ = 0;
  // 墓碑被丢弃。旧表中的 key 互不相同，所以重新放置时不需要比较 key。
  for (std::size_t s = 0; s < old_control.size(); ++s) {
    if (old_control[s] < 0x80) {
      place_fresh(hash_(old_slots[s].key), std::move(old_slots[s]));
    }
  }
}

bool Table::invariants_hold() const {
  std::size_t full = 0, deleted = 0;
  std::unordered_set<std::string_view> keys;
  for (std::size_t s = 0; s < control_.size(); ++s) {
    const std::uint8_t c = control_[s];
    if (c == kDeleted) {
      ++deleted;
      continue;
    }
    if (c == kEmpty) {
      continue;
    }
    if (c >= 0x80) {
      return false; // 未定义的控制字节
    }
    ++full;
    const std::uint64_t h = hash_(slots_[s].key);
    if (c != fingerprint_of(h) || !keys.insert(slots_[s].key).second) {
      return false;
    }
    // 从起始组走到 s 所在的组，途中每一组都不能有空槽。
    for (std::size_t g = start_group(h); g != s / kGroupWidth; g = next_group(g)) {
      if (match_empty_scalar(group(g)) != 0) {
        return false;
      }
    }
  }
  return full == size_ && full + deleted == used_ && used_ <= max_used();
}
} // namespace simd::ch19
