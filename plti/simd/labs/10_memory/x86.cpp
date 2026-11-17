#if defined(__x86_64__)
#include "kernels.hpp"
#include <algorithm>
#include <immintrin.h>

namespace simd::ch10 {
__attribute__((target("avx512f"))) std::uint64_t
sum_u64_avx512(std::span<const std::uint64_t> in) {
  const std::size_t n = in.size();
  const std::uint64_t *p = in.data();
  // 四个累加器形成四条互不依赖的加法链，每轮读 4 块共 256 字节。
  __m512i a0 = _mm512_setzero_si512();
  __m512i a1 = a0;
  __m512i a2 = a0;
  __m512i a3 = a0;
  std::size_t i = 0;
  for (; n - i >= 32; i += 32) {
    a0 = _mm512_add_epi64(a0, _mm512_loadu_si512(p + i));
    a1 = _mm512_add_epi64(a1, _mm512_loadu_si512(p + i + 8));
    a2 = _mm512_add_epi64(a2, _mm512_loadu_si512(p + i + 16));
    a3 = _mm512_add_epi64(a3, _mm512_loadu_si512(p + i + 24));
  }
  for (; n - i >= 8; i += 8) {
    a0 = _mm512_add_epi64(a0, _mm512_loadu_si512(p + i));
  }
  const __m512i acc = _mm512_add_epi64(_mm512_add_epi64(a0, a1), _mm512_add_epi64(a2, a3));
  // GCC 的 _mm512_reduce_add_epi64 按有符号 long long 相加，溢出是未定义行为。
  // 契约要求按模 2^64 回绕，所以把 8 个 lane 存出来按 uint64_t 相加。
  alignas(64) std::uint64_t lanes[8];
  _mm512_store_si512(lanes, acc);
  std::uint64_t sum = sum_u64_scalar(in.subspan(i));
  for (const std::uint64_t x : lanes) {
    sum += x;
  }
  return sum;
}

__attribute__((target("avx512f"))) void copy_avx512(Bytes in, MutableBytes out) {
  const std::size_t n = in.size();
  std::size_t i = 0;
  for (; n - i >= 64; i += 64) {
    _mm512_storeu_si512(out.data() + i, _mm512_loadu_si512(in.data() + i));
  }
  copy_memcpy(in.subspan(i), out.subspan(i));
}

__attribute__((target("avx512f"))) void copy_avx512_stream(Bytes in, MutableBytes out) {
  const std::size_t n = in.size();
  std::uint8_t *dst = out.data();
  // _mm512_stream_si512 要求目的地址 64 字节对齐，否则触发 #GP。先用普通 store 写到对齐处。
  const auto misalign = static_cast<std::size_t>(reinterpret_cast<std::uintptr_t>(dst) % 64);
  const std::size_t head = std::min(n, (64 - misalign) % 64);
  copy_memcpy(in.first(head), out.first(head));
  std::size_t i = head;
  for (; n - i >= 64; i += 64) {
    _mm512_stream_si512(reinterpret_cast<__m512i *>(dst + i), _mm512_loadu_si512(in.data() + i));
  }
  copy_memcpy(in.subspan(i), out.subspan(i));
  // non-temporal store 是弱序的。sfence 保证调用者之后的 store 不会先于它们被其他核看到。
  _mm_sfence();
}
} // namespace simd::ch10
#endif
