# 第 23 章不套用 simd_chapter：三个项目各占一个子目录。
# 子目录中的 .cpp 全部编进库 ch23，读者新增的 x86.cpp、neon.cpp 会被自动收入。
file(GLOB sources CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/*/*.cpp)
add_library(ch23 ${sources})
target_link_libraries(ch23 PUBLIC simd_options ch06 ch12 ch15 ch16 ch18 ch20)
if(SIMD_BUILD_TESTS)
  add_executable(ch23_test test.cpp)
  target_link_libraries(ch23_test PRIVATE ch23 GTest::gtest_main)
  gtest_discover_tests(ch23_test DISCOVERY_MODE PRE_TEST)
endif()
# 第四次交付的基准由读者编写，放在 bench.cpp 中。
if(SIMD_BUILD_BENCHMARKS AND EXISTS ${CMAKE_CURRENT_SOURCE_DIR}/bench.cpp)
  add_executable(ch23_bench bench.cpp)
  target_link_libraries(ch23_bench PRIVATE ch23 benchmark::benchmark_main)
endif()
