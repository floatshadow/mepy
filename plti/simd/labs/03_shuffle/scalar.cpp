#include "kernels.hpp"
#include <utility>

namespace simd::ch03 {
void permute_scalar(Bytes x, Bytes index, MutableBytes y) {
  for (std::size_t i = 0; i < y.size(); ++i) {
    y[i] = x[index[i]];
  }
}

Block64 reverse64_scalar(const Block64 &in) {
  Block64 out{};
  for (std::size_t i = 0; i < 64; ++i) {
    out[i] = in[63 - i];
  }
  return out;
}

Block64 pshufb_model(const Block64 &table, const Block64 &index) {
  Block64 out{};
  for (std::size_t i = 0; i < 64; ++i) {
    // 最高位置零；否则只看低 4 位，并且只在 i 所在的 16 字节子块内选。
    const std::size_t base = i & ~std::size_t{15};
    out[i] = (index[i] & 0x80) ? 0 : table[base + (index[i] & 15)];
  }
  return out;
}

Block64 vpermb_model(const Block64 &table, const Block64 &index) {
  Block64 out{};
  for (std::size_t i = 0; i < 64; ++i) {
    out[i] = table[index[i] & 63]; // 只看低 6 位，没有置零规则
  }
  return out;
}

Block16 tbl_model(const Block16 &table, const Block16 &index) {
  Block16 out{};
  for (std::size_t i = 0; i < 16; ++i) {
    out[i] = index[i] < 16 ? table[index[i]] : 0; // 整个索引字节与表长比较
  }
  return out;
}

Block16 tbx_model(const Block16 &dest, const Block16 &table, const Block16 &index) {
  Block16 out{};
  for (std::size_t i = 0; i < 16; ++i) {
    out[i] = index[i] < 16 ? table[index[i]] : dest[i];
  }
  return out;
}

void transpose4x4_scalar(Matrix4 &m) {
  for (std::size_t r = 0; r < 4; ++r) {
    for (std::size_t c = r + 1; c < 4; ++c) {
      std::swap(m[4 * r + c], m[4 * c + r]);
    }
  }
}
} // namespace simd::ch03
