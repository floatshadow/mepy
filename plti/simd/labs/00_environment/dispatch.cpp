#include "count_equal.hpp"
#include "simd/cpu.hpp"
#include <stdexcept>
namespace simd {
std::string_view name(Backend b) {
  switch (b) {
  case Backend::automatic:
    return "auto";
  case Backend::scalar:
    return "scalar";
  case Backend::autovec:
    return "autovec";
  case Backend::avx512:
    return "avx512";
  case Backend::neon:
    return "neon";
  }
  return "unknown";
}
bool available(Backend b) {
  switch (b) {
  case Backend::automatic:
  case Backend::scalar:
  case Backend::autovec:
    return true;
  case Backend::avx512:
#ifdef SIMD_HAS_AVX512
    return cpu::avx512bw();
#else
    return false;
#endif
  case Backend::neon:
#ifdef SIMD_HAS_NEON
    return cpu::neon();
#else
    return false;
#endif
  }
  return false;
}
Backend best_backend() {
  if (available(Backend::avx512)) {
    return Backend::avx512;
  }
  if (available(Backend::neon)) {
    return Backend::neon;
  }
  return Backend::scalar;
}
CountEqual resolve(Backend b) {
  if (b == Backend::automatic) {
    b = best_backend();
  }
  if (!available(b)) {
    throw std::invalid_argument("当前构建或 CPU 不支持所选后端");
  }
  switch (b) {
  case Backend::scalar:
    return detail::count_scalar;
  case Backend::autovec:
    return detail::count_autovec;
#ifdef SIMD_HAS_AVX512
  case Backend::avx512:
    return detail::count_avx512;
#endif
#ifdef SIMD_HAS_NEON
  case Backend::neon:
    return detail::count_neon;
#endif
  default:
    throw std::invalid_argument("未知后端");
  }
}
std::size_t count_equal(const std::uint8_t *p, std::size_t n, std::uint8_t v, Backend b) {
  return resolve(b)(p, n, v);
}
} // namespace simd
