#include "kernels.hpp"

namespace simd::ch07 {
std::size_t select_aos_from(std::span<const Record> rows, std::size_t begin, std::uint32_t t,
                            std::uint32_t threshold, std::uint32_t *out) {
  std::size_t k = 0;
  for (std::size_t i = begin; i < rows.size(); ++i) {
    // 先写入再决定是否前进，被拒绝的行号会被下一次写入覆盖。
    // 用按位与而非 &&：&& 的短路求值会被编译成分支，选择率 50% 时频繁预测失败。
    out[k] = static_cast<std::uint32_t>(i);
    const unsigned tag_ok = rows[i].tag == t;
    const unsigned value_ok = rows[i].value >= threshold;
    k += tag_ok & value_ok;
  }
  return k;
}

std::size_t select_aos_scalar(std::span<const Record> rows, std::uint32_t t,
                              std::uint32_t threshold, std::span<std::uint32_t> out) {
  return select_aos_from(rows, 0, t, threshold, out.data());
}

Columns to_soa(std::span<const Record> rows) {
  Columns cols;
  cols.tags.resize(rows.size());
  cols.values.resize(rows.size());
  for (std::size_t i = 0; i < rows.size(); ++i) {
    cols.tags[i] = rows[i].tag;
    cols.values[i] = rows[i].value;
  }
  return cols;
}

std::size_t select_soa_from(const Columns &cols, std::size_t begin, std::uint32_t t,
                            std::uint32_t threshold, std::uint32_t *out) {
  std::size_t k = 0;
  for (std::size_t i = begin; i < cols.tags.size(); ++i) {
    out[k] = static_cast<std::uint32_t>(i);
    const unsigned tag_ok = cols.tags[i] == t;
    const unsigned value_ok = cols.values[i] >= threshold;
    k += tag_ok & value_ok;
  }
  return k;
}

std::size_t select_soa_scalar(const Columns &cols, std::uint32_t t, std::uint32_t threshold,
                              std::span<std::uint32_t> out) {
  return select_soa_from(cols, 0, t, threshold, out.data());
}

void histogram_scalar(std::span<const std::uint32_t> idx, std::span<std::uint32_t> counts) {
  for (const std::uint32_t j : idx) {
    ++counts[j];
  }
}
} // namespace simd::ch07
