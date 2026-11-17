#pragma once
// 第 18 章：整数压缩（Stream VByte 格式）。
#include "simd/cpu.hpp"
#include "simd/lab.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <vector>

namespace simd::ch18 {
// ---- 格式 ----
// 四个 uint32 为一组。每个值存成 1..4 个小端有效字节，长度取能表示该值的最小字节数，
// 0 用 1 字节。每组一个控制字节，第 j 个值（j = 0..3）的 len - 1 放在 bit 2j..2j+1。
// 控制字节连续存成 controls，数据字节连续存成 data。最后不足四个的组中，
// 多余字段写 0、不写数据，count 决定有效个数。
struct Encoded {
  std::size_t count;
  std::vector<std::uint8_t> controls, data;
};
Encoded encode(std::span<const std::uint32_t> in);

// 解码器的输入视图，可以由 Encoded 隐式构造。解码器只读不拥有输入，
// 保护页测试用它把 data 放在页尾。
struct EncodedView {
  std::size_t count;
  Bytes controls, data;
  EncodedView(std::size_t n, Bytes c, Bytes d) : count(n), controls(c), data(d) {}
  EncodedView(const Encoded &e) : count(e.count), controls(e.controls), data(e.data) {}
};

constexpr unsigned byte_length(std::uint32_t v) {
  return v < (1u << 8) ? 1 : v < (1u << 16) ? 2 : v < (1u << 24) ? 3 : 4;
}
// 控制字节 c 中第 j 个值的长度。
constexpr unsigned field_length(unsigned c, unsigned j) { return ((c >> (2 * j)) & 3) + 1; }

// 第 c 项是一组四个值共占的数据字节数，属于 4..16。
constexpr std::array<std::uint8_t, 256> make_length_table() {
  std::array<std::uint8_t, 256> table{};
  for (unsigned c = 0; c < 256; ++c) {
    unsigned total = 0;
    for (unsigned j = 0; j < 4; ++j) {
      total += field_length(c, j);
    }
    table[c] = static_cast<std::uint8_t>(total);
  }
  return table;
}

// 第 c 行把一组的有效字节搬到四个 32 位槽：目标字节 4j + b 取源字节 offset_j + b，
// b >= len_j 的位置写 0xFF。0xFF 的最高位为 1，pshufb 输出 0；0xFF >= 16，TBL 也输出 0。
using ShuffleRow = std::array<std::uint8_t, 16>;
constexpr std::array<ShuffleRow, 256> make_shuffle_table() {
  std::array<ShuffleRow, 256> table{};
  for (unsigned c = 0; c < 256; ++c) {
    unsigned offset = 0;
    for (unsigned j = 0; j < 4; ++j) {
      const unsigned len = field_length(c, j);
      for (unsigned b = 0; b < 4; ++b) {
        table[c][4 * j + b] = b < len ? static_cast<std::uint8_t>(offset + b) : 0xFF;
      }
      offset += len;
    }
  }
  return table;
}
inline constexpr std::array<std::uint8_t, 256> length_table = make_length_table();
inline constexpr std::array<ShuffleRow, 256> shuffle_table = make_shuffle_table();

// 长度 [2,1,1,4]：字段 [1,0,0,3]，control = 1 + 0*4 + 0*16 + 3*64 = 193。
static_assert(length_table[193] == 8);
static_assert(shuffle_table[193] ==
              ShuffleRow{0, 1, 0xFF, 0xFF, 2, 0xFF, 0xFF, 0xFF, 3, 0xFF, 0xFF, 0xFF, 4, 5, 6, 7});

// 解码一个完整的组。data 至少要有 length_table[control] 个字节，否则返回 nullopt。
// 多余的字节不读。
std::optional<std::array<std::uint32_t, 4>> decode4_scalar(std::uint8_t control, Bytes data);

// 把 in 的 count 个值解码到 out[0..count)。controls 少于 (count + 3) / 4 个、
// data 不足或 out.size() < count 时返回 false，此时 out[0..count) 的内容未定义。
// controls 与 data 末尾多余的字节被忽略。绝不读 controls、data 之外的字节，
// 绝不写 out[count..)。
using DecodeFn = bool(EncodedView in, std::span<std::uint32_t> out);
bool decode_scalar(EncodedView in, std::span<std::uint32_t> out);
bool decode_ssse3(EncodedView in, std::span<std::uint32_t> out);
bool decode_neon(EncodedView in, std::span<std::uint32_t> out);

// 各解码器共用的前置检查：控制字节个数与输出容量。
inline bool decode_fits(const EncodedView &in, std::span<std::uint32_t> out) {
  return out.size() >= in.count && in.controls.size() >= (in.count + 3) / 4;
}
// 从第 group 组、数据偏移 offset 开始，标量解码剩余的组。要求 decode_fits 已成立、
// offset <= in.data.size()。原生实现用它处理不能安全整块读取的尾部。
bool decode_from_scalar(EncodedView in, std::size_t group, std::size_t offset,
                        std::span<std::uint32_t> out);

inline std::vector<Impl<DecodeFn>> decode_impls() {
  std::vector<Impl<DecodeFn>> v{{"scalar", decode_scalar}};
#if defined(__x86_64__) && !defined(SIMD_NO_NATIVE)
  // SSSE3 不是 x86-64 基线，需要运行时检测。
  if (cpu::ssse3()) {
    v.push_back({"ssse3", decode_ssse3});
  }
#elif defined(__aarch64__) && !defined(SIMD_NO_NATIVE)
  v.push_back({"neon", decode_neon});
#endif
  return v;
}

// ---- 练习 ----
// decode_delta（推荐）：in 存的是差值。out[i] = carry + d[0] + ... + d[i]，按模 2^32 回绕。
// 成功时返回最后一个输出值（空输入返回 carry），它就是下一个 chunk 的 carry。
// 失败条件与 decode_* 相同，失败返回 nullopt。
std::optional<std::uint32_t> decode_delta(EncodedView in, std::span<std::uint32_t> out,
                                          std::uint32_t carry);

// varint_leb128（实践）：普通 7-bit varint。每字节低 7 位是数据（先存低位），
// bit 7 为 1 表示后面还有字节。uint32 至多 5 字节，第 5 字节必须 <= 0x0F。
std::vector<std::uint8_t> leb128_encode(std::span<const std::uint32_t> in);
// 从 in 的开头解码 out.size() 个值，返回消耗的字节数。输入截断、某个值超过 5 字节
// 或超出 32 位时返回 nullopt。
std::optional<std::size_t> leb128_decode(Bytes in, std::span<std::uint32_t> out);
} // namespace simd::ch18
