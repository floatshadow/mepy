// 第 18 章练习。完成一个函数后删掉 todo(...)，对应测试会从 skipped 变为实际检查。
#include "06_prefix_state/kernels.hpp"
#include "kernels.hpp"

namespace simd::ch18 {
std::optional<std::uint32_t> decode_delta(EncodedView, std::span<std::uint32_t>, std::uint32_t) {
  todo("decode_delta");
}

std::vector<std::uint8_t> leb128_encode(std::span<const std::uint32_t>) {
  todo("leb128_encode");
}

std::optional<std::size_t> leb128_decode(Bytes, std::span<std::uint32_t>) {
  todo("leb128_decode");
}
} // namespace simd::ch18
