#pragma once
// 测试共用工具，只被各章 test.cpp 包含。
#include "simd/lab.hpp"
#include <cstdint>
#include <gtest/gtest.h>
#include <random>
#include <vector>
#if defined(__unix__) || defined(__APPLE__)
#include <sys/mman.h>
#include <unistd.h>
#endif

namespace simd::test {
// 运行一段练习测试。练习函数仍是 todo() 时，本测试记为 skipped 而不是失败。
template <class F> void exercise(F &&body) {
  try {
    body();
  } catch (const Todo &e) {
    GTEST_SKIP() << "练习未完成：" << e.what();
  }
}

// 固定种子的随机字节，失败可以复现。
inline std::vector<std::uint8_t> random_bytes(std::size_t n, std::uint32_t seed = 0x51ad) {
  std::mt19937 rng(seed);
  std::vector<std::uint8_t> v(n);
  for (auto &x : v) {
    x = static_cast<std::uint8_t>(rng());
  }
  return v;
}

#if defined(__unix__) || defined(__APPLE__)
// 一页可读写内存，紧接一页不可访问内存。tail(n) 返回贴着边界的 n 个字节，
// 读或写越过末尾一个字节就会触发 SIGSEGV。sanitizer 检查对象边界，
// 保护页检查真实的越页访问，两者互补。
class GuardedBuffer {
public:
  GuardedBuffer() {
    page_ = static_cast<std::size_t>(sysconf(_SC_PAGESIZE));
    void *p = mmap(nullptr, 2 * page_, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) {
      throw std::runtime_error("mmap 失败");
    }
    base_ = static_cast<std::uint8_t *>(p);
    if (mprotect(base_ + page_, page_, PROT_NONE) != 0) {
      munmap(base_, 2 * page_);
      throw std::runtime_error("mprotect 失败");
    }
  }
  GuardedBuffer(const GuardedBuffer &) = delete;
  GuardedBuffer &operator=(const GuardedBuffer &) = delete;
  ~GuardedBuffer() { munmap(base_, 2 * page_); }
  std::size_t capacity() const { return page_; }
  std::uint8_t *tail(std::size_t n) { return base_ + page_ - n; }

private:
  std::size_t page_ = 0;
  std::uint8_t *base_ = nullptr;
};
#endif
} // namespace simd::test
