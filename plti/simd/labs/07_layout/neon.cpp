#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>
#include <bit>

namespace simd::ch07 {
namespace {
// 比较结果每 lane 全 1 或全 0。与 {1,2,4,8} 相与后横向相加，得到 4 位位图。
unsigned bitmap4(uint32x4_t m) {
  static const std::uint32_t weights[4] = {1, 2, 4, 8};
  return vaddvq_u32(vandq_u32(m, vld1q_u32(weights)));
}

// 按位从低到高写出 base + 位号。每块至多 4 次迭代。
std::size_t emit4(unsigned bits, std::uint32_t base, std::uint32_t *out) {
  std::size_t k = 0;
  while (bits != 0) {
    out[k++] = base + static_cast<std::uint32_t>(std::countr_zero(bits));
    bits &= bits - 1;
  }
  return k;
}
} // namespace

std::size_t select_aos_neon(std::span<const Record> rows, std::uint32_t t, std::uint32_t threshold,
                            std::span<std::uint32_t> out) {
  const std::size_t n = rows.size();
  const uint32x4_t tv = vdupq_n_u32(t);
  const uint32x4_t thv = vdupq_n_u32(threshold);
  const auto *p = reinterpret_cast<const std::uint32_t *>(rows.data());
  std::size_t i = 0, k = 0;
  for (; n - i >= 4; i += 4) {
    // LD2 按 2 元素结构读 4 条记录：val[0] 收到 4 个 tag，val[1] 收到 4 个 value。
    const uint32x4x2_t r = vld2q_u32(p + 2 * i);
    const uint32x4_t hit = vandq_u32(vceqq_u32(r.val[0], tv), vcgeq_u32(r.val[1], thv));
    k += emit4(bitmap4(hit), static_cast<std::uint32_t>(i), out.data() + k);
  }
  return k + select_aos_from(rows, i, t, threshold, out.data() + k);
}

std::size_t select_soa_neon(const Columns &cols, std::uint32_t t, std::uint32_t threshold,
                            std::span<std::uint32_t> out) {
  const std::size_t n = cols.tags.size();
  const uint32x4_t tv = vdupq_n_u32(t);
  const uint32x4_t thv = vdupq_n_u32(threshold);
  std::size_t i = 0, k = 0;
  for (; n - i >= 4; i += 4) {
    const uint32x4_t tags = vld1q_u32(cols.tags.data() + i);
    const uint32x4_t values = vld1q_u32(cols.values.data() + i);
    const uint32x4_t hit = vandq_u32(vceqq_u32(tags, tv), vcgeq_u32(values, thv));
    k += emit4(bitmap4(hit), static_cast<std::uint32_t>(i), out.data() + k);
  }
  return k + select_soa_from(cols, i, t, threshold, out.data() + k);
}
} // namespace simd::ch07
#endif
