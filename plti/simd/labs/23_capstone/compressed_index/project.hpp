#pragma once
// 第 23 章项目 B：压缩索引查询。
// 差值用第 18 章的 Stream VByte 格式存放。解码沿用 ch18::decode_* 与 ch06::delta_decode_*，
// 求交沿用 ch20::intersect_*。
#include "18_integer_compression/kernels.hpp"
#include "simd/lab.hpp"
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

namespace simd::ch23::index {
// 可选的块摘要。一块覆盖连续若干个完整的组，块的值个数由读者选定，须为 4 的倍数。
struct BlockSummary {
  std::uint32_t min;         // 块内第一个值
  std::uint32_t max;         // 块内最后一个值
  std::uint32_t data_offset; // 块的第一个数据字节在 deltas.data 中的位置
};

// 严格递增集合 v 的压缩表示。deltas 存 d[0] = v[0]、d[i] = v[i] - v[i - 1]，
// 与 ch18::encode(d) 的输出逐字节相同。
struct EncodedSet {
  ch18::Encoded deltas;
  std::vector<BlockSummary> blocks; // 为空表示不用块摘要
};

// 压缩率的分子：控制字节、数据字节与块摘要一起计算。count 不计入。
inline std::size_t encoded_bytes(const EncodedSet &s) {
  return s.deltas.controls.size() + s.deltas.data.size() + s.blocks.size() * sizeof(BlockSummary);
}

// values 必须严格递增，否则抛 std::invalid_argument。空集合合法。
EncodedSet encode(std::span<const std::uint32_t> values);

// 恢复全部值。deltas 不满足 ch18::decode_* 的成功条件，或恢复出的值不严格递增
// （差值为 0，或前缀和超过 2^32 - 1 而回绕）时抛 std::invalid_argument。
std::vector<std::uint32_t> decode(const EncodedSet &s);

// 返回两个集合的交集，递增。a 与 b 必须是 encode 的输出。
// 实现可以用块摘要跳过不相交的区间，被跳过的块不要求检查合法性。
std::vector<std::uint32_t> intersect(const EncodedSet &a, const EncodedSet &b);
} // namespace simd::ch23::index
