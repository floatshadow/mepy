#!/bin/sh
# 第 22.2 节的实验：文件级 ISA 选项让 inline 函数带着新指令进入基线代码。
# 需要 g++、binutils 与 qemu-x86_64。产物写在临时目录中，结束时删除。
set -eu
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
CXX=${CXX:-g++}
flags="-std=c++20 -O0" # Debug 构建：inline 函数不内联，各自生成弱定义

$CXX $flags -c "$src/main.cpp" -o main.o
$CXX $flags -mavx512f -mavx512bw -c "$src/wide.cpp" -o wide.o
$CXX $flags -c "$src/wide_attr.cpp" -o wide_attr.o
echo "== wide.o 与 main.o 中的弱符号（nm 类型 W）"
nm -C wide.o | grep ' W '
nm -C main.o | grep ' W '

exec 3>&2 2>/dev/null # 让 shell 的 "Illegal instruction" 提示不出现在输出中
for objs in "wide.o main.o" "main.o wide.o" "wide_attr.o main.o"; do
  # shellcheck disable=SC2086
  $CXX $objs -o prog
  echo "== 链接顺序：$objs"
  printf '  最终程序中 std::__popcount<unsigned long> 的实现：'
  objdump -d --no-show-raw-insn -C prog |
    awk '/<int std::__popcount<unsigned long>\(unsigned long\)>:$/ {f = 1; next} /^$/ {f = 0} f' |
    grep -oE 'popcnt|__popcountdi2' | head -1
  for cpu in Penryn Nehalem; do
    printf '  qemu-x86_64 -cpu %s：' "$cpu"
    if r=$(qemu-x86_64 -cpu "$cpu" ./prog 2>/dev/null); then
      echo "输出 $r"
    else
      echo "退出状态 $?（132 = 128 + SIGILL）"
    fi
  done
done

exec 2>&3
for v in 1 2 3; do
  printf '== lambda.cpp VARIANT=%s：' "$v"
  if $CXX -std=c++20 -O2 -Wno-psabi -DVARIANT=$v -c "$src/lambda.cpp" -o lambda.o 2>err.txt; then
    echo "编译通过"
  else
    grep -m1 -o "error: .*" err.txt
  fi
done
