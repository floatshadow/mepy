#include "kernels.hpp"
#include <algorithm>
#include <cstring>

namespace simd::ch21 {
// 连续两个相同字节读改写同一个计数器：后一次 load 要等前一次 store 转发过来。
Histogram histogram_scalar(Bytes in) {
  Histogram counts{};
  for (const std::uint8_t x : in) {
    ++counts[x];
  }
  return counts;
}

// 相邻 4 个字节写 4 张不同的子表，同一张子表上的读改写相隔 4 个字节。
Histogram histogram_scalar4(Bytes in) {
  std::array<Histogram, 4> sub{};
  const std::size_t n = in.size();
  std::size_t i = 0;
  for (; n - i >= 4; i += 4) {
    ++sub[0][in[i]];
    ++sub[1][in[i + 1]];
    ++sub[2][in[i + 2]];
    ++sub[3][in[i + 3]];
  }
  for (; i < n; ++i) {
    ++sub[0][in[i]];
  }
  Histogram counts;
  for (std::size_t k = 0; k < 256; ++k) {
    counts[k] = sub[0][k] + sub[1][k] + sub[2][k] + sub[3][k];
  }
  return counts;
}

std::size_t common_prefix_scalar(Bytes a, Bytes b) {
  const std::size_t n = std::min(a.size(), b.size());
  std::size_t i = 0;
  while (i < n && a[i] == b[i]) {
    ++i;
  }
  return i;
}

namespace {
constexpr unsigned hash_bits = 14;

std::uint32_t hash4(const std::uint8_t *p) {
  std::uint32_t v;
  std::memcpy(&v, p, 4);
  return (v * 2654435761u) >> (32 - hash_bits); // Knuth 乘法 hash，取高位
}
} // namespace

LzStats lz_greedy(Bytes in, CommonPrefixFn *prefix, unsigned max_candidates) {
  const std::size_t n = in.size();
  std::vector<std::int64_t> head(std::size_t{1} << hash_bits, -1);
  std::vector<std::int64_t> prev(n, -1);
  // 把位置 p 插到它的 hash 链表头。p + 4 > n 时没有完整的 4 字节，不插入。
  auto insert = [&](std::size_t p) {
    if (p + lz_min_match <= n) {
      const std::uint32_t h = hash4(in.data() + p);
      prev[p] = head[h];
      head[h] = static_cast<std::int64_t>(p);
    }
  };
  LzStats s;
  std::size_t i = 0;
  while (i < n) {
    std::size_t best = 0;
    if (i + lz_min_match <= n) {
      const Bytes here = in.subspan(i, std::min(lz_max_match, n - i));
      std::int64_t c = head[hash4(in.data() + i)];
      // hash 相同不保证内容相同，每个候选都要用 prefix 验证。
      for (unsigned k = 0; k < max_candidates && c >= 0; ++k) {
        const auto pos = static_cast<std::size_t>(c);
        if (i - pos > lz_window) {
          break;
        }
        ++s.candidates;
        // 候选在 i 之前，in[pos..) 可以与 here 重叠，对应 LZ77 的重叠复制。
        best = std::max(best, prefix(in.subspan(pos), here));
        c = prev[pos];
      }
    }
    if (best >= lz_min_match) {
      ++s.matches;
      s.matched_bytes += best;
      for (const std::size_t e = i + best; i < e; ++i) {
        insert(i);
      }
    } else {
      ++s.literals;
      insert(i);
      ++i;
    }
  }
  return s;
}
} // namespace simd::ch21
