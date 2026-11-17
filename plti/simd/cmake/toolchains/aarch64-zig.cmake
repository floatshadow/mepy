# 没有 aarch64-linux-gnu-g++ 时，可用 zig 自带的 clang 与 musl 交叉编译静态程序：
#   cmake --preset aarch64-zig    （zig 需在 PATH 中，或设置 ZIG 环境变量）
# 静态程序可直接由 qemu-aarch64 运行；同样只验证正确性。
set(CMAKE_SYSTEM_NAME Linux)
set(CMAKE_SYSTEM_PROCESSOR aarch64)
if(DEFINED ENV{ZIG})
  set(ZIG $ENV{ZIG})
else()
  find_program(ZIG zig REQUIRED)
endif()
set(CMAKE_CXX_COMPILER ${ZIG} c++ -target aarch64-linux-musl)
find_program(QEMU_AARCH64 qemu-aarch64)
if(QEMU_AARCH64)
  set(CMAKE_CROSSCOMPILING_EMULATOR ${QEMU_AARCH64})
endif()
set(CMAKE_FIND_ROOT_PATH_MODE_PROGRAM NEVER)
set(CMAKE_FIND_ROOT_PATH_MODE_PACKAGE ONLY)
