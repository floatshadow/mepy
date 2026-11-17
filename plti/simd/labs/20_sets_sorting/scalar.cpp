#include "kernels.hpp"
#include <bit>

namespace simd::ch20 {
std::size_t merge_continue(Set a, Set b, std::size_t i, std::size_t j,
                           std::span<std::uint32_t> out, std::size_t k) {
  while (i < a.size() && j < b.size()) {
    if (a[i] < b[j]) {
      ++i;
    } else if (b[j] < a[i]) {
      ++j;
    } else {
      out[k++] = a[i];
      ++i;
      ++j;
    }
  }
  return k;
}

std::size_t intersect_merge(Set a, Set b, std::span<std::uint32_t> out) {
  return merge_continue(a, b, 0, 0, out, 0);
}

// 返回 [lo, b.size()) 中第一个 b[p] >= x 的 p，不存在时返回 b.size()。
// 前提：lo == 0 或 b[lo - 1] < x。先以 1, 2, 4, ... 的步长向前探测，再在最后一段中二分。
std::size_t gallop(Set b, std::size_t lo, std::uint32_t x) {
  std::size_t hi = lo;
  std::size_t step = 1;
  while (hi < b.size() && b[hi] < x) {
    lo = hi + 1; // 不变量：b[lo - 1] < x
    hi += step;
    step *= 2;
  }
  // 答案在 [lo, hi] 中：hi < size 时 b[hi] >= x；否则答案在 [lo, size] 中。
  hi = std::min(hi, b.size());
  return static_cast<std::size_t>(std::lower_bound(b.begin() + static_cast<std::ptrdiff_t>(lo),
                                                   b.begin() + static_cast<std::ptrdiff_t>(hi),
                                                   x) -
                                  b.begin());
}

std::size_t intersect_galloping(Set a, Set b, std::span<std::uint32_t> out) {
  if (a.size() > b.size()) {
    std::swap(a, b); // 让 a 是较小的集合
  }
  std::size_t k = 0;
  std::size_t lo = 0; // a 递增，下一个元素的位置不会在 lo 之前
  for (const std::uint32_t x : a) {
    lo = gallop(b, lo, x);
    if (lo == b.size()) {
      break;
    }
    if (b[lo] == x) {
      out[k++] = x;
      ++lo;
    }
  }
  return k;
}

std::uint64_t bitset_and_count_scalar(std::span<const std::uint64_t> a,
                                      std::span<const std::uint64_t> b) {
  std::uint64_t count = 0;
  for (std::size_t i = 0; i < a.size(); ++i) {
    count += static_cast<std::uint64_t>(std::popcount(a[i] & b[i]));
  }
  return count;
}

void sort8_scalar(std::array<std::uint32_t, 8> &v) {
  for (const auto [lo, hi] : sort8_network) {
    const std::uint32_t x = std::min(v[lo], v[hi]);
    const std::uint32_t y = std::max(v[lo], v[hi]);
    v[lo] = x;
    v[hi] = y;
  }
}

void sort8_columns_from(std::span<std::uint32_t> rows, std::size_t width, std::size_t c) {
  for (; c < width; ++c) {
    std::array<std::uint32_t, 8> col;
    for (std::size_t r = 0; r < 8; ++r) {
      col[r] = rows[r * width + c];
    }
    sort8_scalar(col);
    for (std::size_t r = 0; r < 8; ++r) {
      rows[r * width + c] = col[r];
    }
  }
}

void sort8_columns_scalar(std::span<std::uint32_t> rows, std::size_t width) {
  sort8_columns_from(rows, width, 0);
}
} // namespace simd::ch20
