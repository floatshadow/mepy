PRESET ?= release
JOBS ?= 8
CMAKE_ARGS ?=
CH ?= 00
BENCH_ARGS ?=
.PHONY: all configure build test bench sanitize aarch64 asm format format-check tidy clean
all: build
configure:
	cmake --preset $(PRESET) $(CMAKE_ARGS)
build: configure
	cmake --build --preset $(PRESET) --parallel $(JOBS)
test: build
	ctest --preset $(PRESET)
# make bench CH=05 运行第 5 章的基准
bench: build
	./build/$(PRESET)/labs/$(CH)_*/ch$(CH)_bench $(BENCH_ARGS)
sanitize:
	$(MAKE) test PRESET=asan
# 交叉编译到 AArch64，并在 qemu-aarch64 下运行测试（只验证正确性）
aarch64:
	$(MAKE) test PRESET=aarch64-zig
asm: build
	python3 tools/assembly.py build/$(PRESET)
format:
	python3 tools/quality.py format
format-check:
	python3 tools/quality.py format-check
tidy: configure
	python3 tools/quality.py tidy --build build/$(PRESET) --jobs $(JOBS)
clean:
	cmake --build --preset $(PRESET) --target clean
