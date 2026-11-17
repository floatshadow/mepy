# 高级 SIMD 编程：AVX-512 与 NEON

这是一份中文自学教程，内容从字节、mask 与重排出发，一直讲到解析器、压缩格式与数据结构。主线 ISA 是 x86-64 的 AVX-512 与 AArch64 的 NEON，语言是 C++20。每章是 `labs/` 下的一个目录。目录中的 `README.md` 是正文，正文逐段讲解同一目录中可编译、已测试的代码，最后给出练习。写法参照 [PLFA](https://plfa.github.io/)。

读者需要能读 C++，了解指针、位运算和整数表示。不要求事先读过 CPU 手册或写过汇编。

## 构建

需要 GCC 或 Clang、CMake ≥ 3.24、Ninja。测试用 GoogleTest，基准用 Google Benchmark。本机缺少这两个库时，CMake 会下载固定版本。

```sh
make test                  # Release 构建并运行全部测试
make bench CH=05           # 运行第 5 章的基准
make sanitize              # Debug + ASan/UBSan
make aarch64               # 用 zig 交叉编译到 AArch64，在 qemu-aarch64 下运行测试
./build/release/labs/04_classification/ch04_test   # 只运行第 4 章
```

在 x86 机器上，`make aarch64` 可以检查 NEON 代码的正确性，前提是装有 [zig](https://ziglang.org/download/)（放在 `PATH` 中，或用环境变量 `ZIG` 指定）和 `qemu-user`。qemu 的运行时间不反映任何真实 CPU 的性能。AVX-512 实现在运行时检测 CPU 特性，不支持的机器上对应测试只运行标量部分。

## 章节

| 章 | 主题 |
|---|---|
| [00](labs/00_environment/) | 建立可信的实验环境：基线、测试、汇编与基准 |
| [01](labs/01_element_semantics/) | 元素语义、整数范围与转换 |
| [02](labs/02_masks/) | 比较、mask 与位置提取 |
| [03](labs/03_shuffle/) | Shuffle、局部边界与转置 |
| [04](labs/04_classification/) | 用寄存器查表完成字符分类 |
| [05](labs/05_compaction/) | Compress、expand 与变长输出 |
| [06](labs/06_prefix_state/) | 前缀计算与块级状态 |
| [07](labs/07_layout/) | 布局、间接访问与冲突 |
| [08](labs/08_dependency_chains/) | 延迟、吞吐量与独立依赖链 |
| [09](labs/09_execution_resources/) | 执行资源与生成代码 |
| [10](labs/10_memory/) | 内存、向量宽度与测量设计 |
| [11](labs/11_scanner/) | Scanner 与 lexer：快进到有意义的位置 |
| [12](labs/12_json_csv/) | JSON 结构索引与 CSV |
| [13](labs/13_utf8/) | UTF-8 验证 |
| [14](labs/14_encoding/) | Hex 与 Base64 |
| [15](labs/15_numbers/) | 数字解析与 SWAR |
| [16](labs/16_matching/) | 子串与多模式匹配 |
| [17](labs/17_bitslicing/) | 位平面与 bitslicing |
| [18](labs/18_integer_compression/) | 整数压缩：让格式服务于解码 |
| [19](labs/19_hash_selection/) | 哈希元数据与 selection |
| [20](labs/20_sets_sorting/) | 集合交集与排序网络 |
| [21](labs/21_advanced_topics/) | 进阶方向：寻找新的并行维度 |
| [22](labs/22_portability/) | 分派、尾部与 SVE |
| [23](labs/23_capstone/) | 毕业项目 |

第 1 至 4 章是后面所有章节的基础。第 8 至 10 章讲性能分析，应在报告任何速度结论之前读完。之后可以按兴趣选路线：文本处理走 11 → 12 → 13 → 14 → 15，数据处理走 5 → 7 → 18 → 19 → 20，模式匹配走 2 → 6 → 16 → 17。

## 每章的文件

| 文件 | 作用 |
|---|---|
| `README.md` | 正文 |
| `kernels.hpp` | 契约、声明与实现列表 `*_impls()` |
| `scalar.cpp` / `x86.cpp` / `neon.cpp` | 标量参考实现与两种原生实现 |
| `exercises.cpp` | 练习占位。删掉 `todo(...)` 写出实现后，`ChNNExercise.*` 测试从 skipped 变为实际检查 |
| `test.cpp` / `bench.cpp` | 差分测试与基准（只有部分章节有基准） |

正文中标有 `file=` 的代码块由 `tools/check_snippets.py` 检查，保证与源文件一致。`include/simd/` 是各章共用的小工具，`tools/` 提供汇编导出、格式检查和基准记录脚本。
