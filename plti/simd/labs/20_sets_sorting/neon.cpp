#if defined(__aarch64__)
#include "kernels.hpp"
#include <arm_neon.h>
#include <bit>
#include <cstring>

namespace simd::ch20 {
// 4 个比较结果（全 1 / 全 0）与这些权重相与再横向相加，得到 4 位 mask。
alignas(16) constexpr std::uint32_t lane_bits[4] = {1, 2, 4, 8};

std::size_t intersect_block_neon(Set a, Set b, std::span<std::uint32_t> out) {
  const uint32x4_t weights = vld1q_u32(lane_bits);
  std::size_t i = 0;
  std::size_t j = 0;
  std::size_t k = 0;
  while (a.size() - i >= 4 && b.size() - j >= 4) {
    const uint32x4_t va = vld1q_u32(a.data() + i);
    const uint32x4_t vb = vld1q_u32(b.data() + j);
    // vextq_u32(vb, vb, r) 的 lane l 是 b[(l + r) % 4]，与 x86 版的三次轮转相同。
    const uint32x4_t eq01 = vorrq_u32(vceqq_u32(va, vb), vceqq_u32(va, vextq_u32(vb, vb, 1)));
    const uint32x4_t eq23 =
        vorrq_u32(vceqq_u32(va, vextq_u32(vb, vb, 2)), vceqq_u32(va, vextq_u32(vb, vb, 3)));
    const uint32x4_t eq = vorrq_u32(eq01, eq23);
    const unsigned m = vaddvq_u32(vandq_u32(eq, weights));
    const uint8x16_t packed =
        vqtbl1q_u8(vreinterpretq_u8_u32(va), vld1q_u8(compress4_table[m].data()));
    const auto cnt = static_cast<std::size_t>(std::popcount(m));
    if (out.size() - k >= 4) {
      vst1q_u8(reinterpret_cast<std::uint8_t *>(out.data() + k), packed); // 写入 [k, k + 4)
    } else {
      // 剩余容量不足 4 个元素时，完整 store 会越过 out 的末尾，改为只复制有效的 cnt 个。
      std::uint32_t tmp[4];
      vst1q_u8(reinterpret_cast<std::uint8_t *>(tmp), packed);
      std::memcpy(out.data() + k, tmp, cnt * sizeof(std::uint32_t));
    }
    k += cnt;
    const std::uint32_t amax = a[i + 3];
    const std::uint32_t bmax = b[j + 3];
    i += amax <= bmax ? 4 : 0;
    j += bmax <= amax ? 4 : 0;
  }
  return merge_continue(a, b, i, j, out, k);
}

std::uint64_t bitset_and_count_neon(std::span<const std::uint64_t> a,
                                    std::span<const std::uint64_t> b) {
  const std::size_t n = a.size();
  uint64x2_t total = vdupq_n_u64(0);
  std::size_t i = 0;
  while (n - i >= 2) {
    // vcntq_u8 给出每个字节的置位数，至多 8。31 * 8 = 248 <= 255，
    // 所以 uint8 累加器连续累加 31 块后必须拓宽并倒进 uint64 累加器。
    uint8x16_t acc = vdupq_n_u8(0);
    for (int block = 0; block < 31 && n - i >= 2; ++block, i += 2) {
      const uint8x16_t x = vreinterpretq_u8_u64(vld1q_u64(a.data() + i));
      const uint8x16_t y = vreinterpretq_u8_u64(vld1q_u64(b.data() + i));
      acc = vaddq_u8(acc, vcntq_u8(vandq_u8(x, y)));
    }
    total = vpadalq_u32(total, vpaddlq_u16(vpaddlq_u8(acc)));
  }
  return vaddvq_u64(total) + bitset_and_count_scalar(a.subspan(i), b.subspan(i));
}

void sort8_columns_neon(std::span<std::uint32_t> rows, std::size_t width) {
  std::uint32_t *p = rows.data();
  std::size_t c = 0;
  for (; width - c >= 4; c += 4) {
    uint32x4_t v[8];
    for (std::size_t r = 0; r < 8; ++r) {
      v[r] = vld1q_u32(p + r * width + c);
    }
#pragma GCC unroll 19
    for (const auto [lo, hi] : sort8_network) {
      const uint32x4_t x = vminq_u32(v[lo], v[hi]);
      v[hi] = vmaxq_u32(v[lo], v[hi]);
      v[lo] = x;
    }
    for (std::size_t r = 0; r < 8; ++r) {
      vst1q_u32(p + r * width + c, v[r]);
    }
  }
  sort8_columns_from(rows, width, c);
}
} // namespace simd::ch20
#endif
