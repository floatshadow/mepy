#include "kernels.hpp"

namespace simd::ch08 {
// 一个累加器，从左到右。每次加法都读上一次的 s，n 次加法串成一条依赖链。
// 没有 -ffast-math 时编译器不得改变浮点加法的顺序，所以这条链会原样保留到机器码。
float sum_scalar(std::span<const float> in) {
  float s = 0.0f;
  for (const float x : in) {
    s += x;
  }
  return s;
}
} // namespace simd::ch08
