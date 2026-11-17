#include "kernels.hpp"

namespace simd::ch19 {
std::uint16_t candidates_scalar(const std::uint8_t *control, std::uint8_t tag) {
  std::uint16_t m = 0;
  for (unsigned i = 0; i < kGroupWidth; ++i) {
    m |= static_cast<std::uint16_t>((control[i] == tag ? 1u : 0u) << i);
  }
  return m;
}

std::uint16_t match_empty_scalar(const std::uint8_t *control) {
  return candidates_scalar(control, kEmpty);
}

std::uint64_t hash_key(std::string_view key) {
  std::uint64_t h = 0xcbf29ce484222325u; // FNV-1a 64 的初始值
  for (const char c : key) {
    h = (h ^ static_cast<std::uint8_t>(c)) * 0x100000001b3u;
  }
  // FNV-1a 的乘法只把低位向高位传播，低 7 位只由一个 128 状态的递推决定。
  // fingerprint 取的正是低 7 位，所以再用 splitmix64 的终结步骤把高位混回低位。
  h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9u;
  h = (h ^ (h >> 27)) * 0x94d049bb133111ebu;
  return h ^ (h >> 31);
}

void select_lt_from(std::span<const std::int32_t> column, std::int32_t bound, Representation rep,
                    std::size_t i, Selection &out) {
  for (; i < column.size(); ++i) {
    if (column[i] >= bound) {
      continue;
    }
    switch (rep) {
    case Representation::bitmap:
      out.bitmap[i / 64] |= std::uint64_t{1} << (i % 64);
      break;
    case Representation::indices:
      out.indices.push_back(static_cast<std::uint32_t>(i));
      break;
    case Representation::values:
      out.values.push_back(column[i]);
      break;
    }
  }
}

Selection select_lt_scalar(std::span<const std::int32_t> column, std::int32_t bound,
                           Representation rep) {
  Selection out;
  if (rep == Representation::bitmap) {
    out.bitmap.assign((column.size() + 63) / 64, 0);
  }
  select_lt_from(column, bound, rep, 0, out);
  return out;
}
} // namespace simd::ch19
