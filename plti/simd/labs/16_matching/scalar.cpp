#include "kernels.hpp"
#include <random>
#include <string_view>

namespace simd::ch16 {
void find_all_scalar_into(Bytes text, Bytes pattern, std::size_t base,
                          std::vector<std::size_t> &out) {
  const std::size_t n = text.size();
  const std::size_t m = pattern.size();
  if (m > n) {
    return;
  }
  // 合法起点 i = 0..n-m。m = 0 时内层循环不执行，每个起点都匹配。
  for (std::size_t i = 0; i + m <= n; ++i) {
    std::size_t j = 0;
    while (j < m && text[i + j] == pattern[j]) {
      ++j;
    }
    if (j == m) {
      out.push_back(base + i);
    }
  }
}

std::vector<std::size_t> find_all_scalar(Bytes text, Bytes pattern) {
  std::vector<std::size_t> out;
  find_all_scalar_into(text, pattern, 0, out);
  return out;
}

void shift_and_into(Bytes text, Bytes pattern, std::size_t base, std::vector<std::size_t> &out) {
  const std::size_t n = text.size();
  const std::size_t m = pattern.size();
  if (m == 0 || m > n) {
    find_all_scalar_into(text, pattern, base, out);
    return;
  }
  // M[c] 的 bit j 为 1 当且仅当 p[j] == c。
  std::array<std::uint64_t, 256> M{};
  for (std::size_t j = 0; j < m; ++j) {
    M[pattern[j]] |= std::uint64_t{1} << j;
  }
  const std::uint64_t full = std::uint64_t{1} << (m - 1);
  // D 的 bit j 为 1 当且仅当 text[k-j..k] == p[0..j]，即以 k 结尾的后缀匹配模式前 j+1 个字节。
  std::uint64_t D = 0;
  for (std::size_t k = 0; k < n; ++k) {
    D = ((D << 1) | 1) & M[text[k]];
    if (D & full) {
      out.push_back(base + k + 1 - m);
    }
  }
}

std::vector<std::size_t> find_all_shift_and(Bytes text, Bytes pattern) {
  std::vector<std::size_t> out;
  shift_and_into(text, pattern, 0, out);
  return out;
}

std::size_t prefilter_candidates(Bytes text, Bytes pattern, std::size_t a, std::size_t b) {
  const std::size_t n = text.size();
  const std::size_t m = pattern.size();
  std::size_t count = 0;
  for (std::size_t i = 0; m <= n && i + m <= n; ++i) {
    count += text[i + a] == pattern[a] && text[i + b] == pattern[b];
  }
  return count;
}

std::vector<std::uint8_t> english_like_text(std::size_t n, std::uint32_t seed) {
  static constexpr std::string_view words[64] = {
      "the",    "of",     "and",    "to",      "in",       "a",      "is",      "that",
      "for",    "it",     "as",     "was",     "with",     "be",     "by",      "on",
      "not",    "he",     "this",   "are",     "or",       "his",    "from",    "at",
      "which",  "but",    "have",   "an",      "had",      "they",   "you",     "were",
      "their",  "one",    "all",    "we",      "can",      "her",    "has",     "there",
      "been",   "if",     "more",   "when",    "will",     "would",  "who",     "so",
      "no",     "time",   "people", "market",  "system",   "between", "question", "number",
      "string", "pattern", "search", "vector", "memory",   "program", "simple",  "result"};
  std::mt19937 rng(seed);
  std::vector<std::uint8_t> v;
  v.reserve(n + 16);
  while (v.size() < n) {
    for (const char c : words[rng() % 64]) {
      v.push_back(static_cast<std::uint8_t>(c));
    }
    const unsigned r = rng() % 32;
    const std::string_view sep = r == 0 ? ".\n" : r < 3 ? ". " : r < 5 ? ", " : " ";
    for (const char c : sep) {
      v.push_back(static_cast<std::uint8_t>(c));
    }
  }
  v.resize(n);
  return v;
}
} // namespace simd::ch16
