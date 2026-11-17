// 三种写法只差辅助函数 add1 的声明方式，用 -DVARIANT=1/2/3 选择。
#include <immintrin.h>

#if VARIANT == 2
__attribute__((always_inline)) inline __m512i add1(__m512i x) {
  return _mm512_add_epi8(x, _mm512_set1_epi8(1));
}
#elif VARIANT == 3
__attribute__((target("avx512f,avx512bw"))) inline __m512i add1(__m512i x) {
  return _mm512_add_epi8(x, _mm512_set1_epi8(1));
}
#endif

__attribute__((target("avx512f,avx512bw"))) void add_one(char *p) {
#if VARIANT == 1
  // lambda 的函数调用运算符是另一个函数，不继承外层的 target 属性。
  auto add1 = [](__m512i x) { return _mm512_add_epi8(x, _mm512_set1_epi8(1)); };
#endif
  _mm512_storeu_si512(p, add1(_mm512_loadu_si512(p)));
}
