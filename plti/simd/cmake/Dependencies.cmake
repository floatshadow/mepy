include(FetchContent)
# 优先使用本机包；离线时设 SIMD_FETCH_DEPS=OFF，或指定 FETCHCONTENT_SOURCE_DIR_*。
if(SIMD_BUILD_TESTS)
  find_package(GTest 1.12 CONFIG QUIET)
  if(NOT GTest_FOUND)
    if(NOT SIMD_FETCH_DEPS)
      message(FATAL_ERROR "缺少 GoogleTest：安装开发包或设置 GTest_DIR")
    endif()
    set(INSTALL_GTEST OFF CACHE BOOL "" FORCE)
    FetchContent_Declare(googletest
      GIT_REPOSITORY https://github.com/google/googletest.git
      GIT_TAG v1.15.2 GIT_SHALLOW TRUE)
    FetchContent_MakeAvailable(googletest)
  endif()
endif()
if(SIMD_BUILD_BENCHMARKS)
  find_package(benchmark 1.7 CONFIG QUIET)
  if(NOT benchmark_FOUND)
    if(NOT SIMD_FETCH_DEPS)
      message(FATAL_ERROR "缺少 Google Benchmark：安装开发包或设置 benchmark_DIR")
    endif()
    set(BENCHMARK_ENABLE_TESTING OFF CACHE BOOL "" FORCE)
    set(BENCHMARK_ENABLE_INSTALL OFF CACHE BOOL "" FORCE)
    FetchContent_Declare(googlebenchmark
      GIT_REPOSITORY https://github.com/google/benchmark.git
      GIT_TAG v1.9.1 GIT_SHALLOW TRUE)
    FetchContent_MakeAvailable(googlebenchmark)
  endif()
endif()
