#include "count_equal.hpp"
#include <array>
#include <iostream>
#include <string_view>
int main(int argc, char **argv) {
  auto chosen = simd::Backend::automatic;
  if (argc > 2) {
    std::cerr << "用法：simd_demo [auto|scalar|autovec|avx512|neon]\n";
    return 2;
  }
  if (argc == 2) {
    bool found = false;
    for (auto b : {simd::Backend::automatic, simd::Backend::scalar, simd::Backend::autovec,
                   simd::Backend::avx512, simd::Backend::neon}) {
      if (std::string_view(argv[1]) == simd::name(b)) {
        chosen = b;
        found = true;
      }
    }
    if (!found) {
      std::cerr << "未知后端\n";
      return 2;
    }
  }
  try {
    const std::array<std::uint8_t, 5> input{'a', ',', 'b', ',', 0};
    const auto count = simd::count_equal(input.data(), input.size(), ',', chosen);
    std::cout << "后端："
              << simd::name(chosen == simd::Backend::automatic ? simd::best_backend() : chosen)
              << "，逗号计数：" << count << '\n';
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
