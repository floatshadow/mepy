#pragma once
// 运行时特性检测。编译器能生成某条指令，不等于当前 CPU 和操作系统允许执行它，
// 所以每个原生实现在加入 impls() 之前都要经过这里的检查。
#if defined(__aarch64__) && defined(__linux__)
#include <sys/auxv.h>
#endif

namespace simd::cpu {
#if defined(__x86_64__)
// GCC / Clang 的 __builtin_cpu_supports 同时检查 CPUID 与操作系统是否保存
// 对应的寄存器状态（XGETBV），只查 CPUID 不足以证明可以执行。
inline bool avx512f() { return __builtin_cpu_supports("avx512f"); }
inline bool avx512bw() { return avx512f() && __builtin_cpu_supports("avx512bw"); }
inline bool avx512vl() { return avx512bw() && __builtin_cpu_supports("avx512vl"); }
inline bool avx512cd() { return avx512f() && __builtin_cpu_supports("avx512cd"); }
inline bool avx512vpopcntdq() { return avx512f() && __builtin_cpu_supports("avx512vpopcntdq"); }
inline bool avx512vbmi() { return avx512bw() && __builtin_cpu_supports("avx512vbmi"); }
inline bool avx512vbmi2() { return avx512bw() && __builtin_cpu_supports("avx512vbmi2"); }
inline bool pclmul() { return __builtin_cpu_supports("pclmul"); }
inline bool gfni() { return avx512bw() && __builtin_cpu_supports("gfni"); }
inline bool ssse3() { return __builtin_cpu_supports("ssse3"); }
inline bool sse41() { return __builtin_cpu_supports("sse4.1"); }
inline bool bmi2() { return __builtin_cpu_supports("bmi2"); }
#else
inline bool avx512f() { return false; }
inline bool avx512bw() { return false; }
inline bool avx512vl() { return false; }
inline bool avx512cd() { return false; }
inline bool avx512vpopcntdq() { return false; }
inline bool avx512vbmi() { return false; }
inline bool avx512vbmi2() { return false; }
inline bool pclmul() { return false; }
inline bool gfni() { return false; }
inline bool ssse3() { return false; }
inline bool sse41() { return false; }
inline bool bmi2() { return false; }
#endif

#if defined(__aarch64__)
// 本工程的 AArch64 目标把 Advanced SIMD（NEON）当作基线。
inline bool neon() { return true; }
#else
inline bool neon() { return false; }
#endif

#if defined(__aarch64__) && defined(__linux__) && defined(HWCAP_SVE)
inline bool sve() { return (getauxval(AT_HWCAP) & HWCAP_SVE) != 0; }
#else
inline bool sve() { return false; }
#endif
} // namespace simd::cpu
