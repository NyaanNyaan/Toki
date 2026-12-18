cmake_minimum_required(VERSION 3.16)
project(Toki LANGUAGES CXX)

option(TOKI_AVX2 "Use AVX2 for the transposition table (x86-64 only)" OFF)
option(TOKI_NATIVE "Tune all code for the build machine" OFF)
if(NOT CMAKE_CONFIGURATION_TYPES AND NOT CMAKE_BUILD_TYPE)
    set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type" FORCE)
endif()
if(NOT CMAKE_SIZEOF_VOID_P EQUAL 8 OR NOT CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang" OR MSVC)
    message(FATAL_ERROR "Toki requires 64-bit GCC or Clang with __uint128_t (on Windows use MinGW-w64).")
endif()

find_package(Threads REQUIRED)
add_executable(toki
    src/usi.cpp src/solve.cpp src/shortcuts.cpp src/history.cpp src/board.cpp src/board_block.cpp
    src/dfpn.cpp src/proof.cpp src/analysis.cpp src/verify.cpp src/retraces.cpp
    src/detour.cpp src/pawn_return.cpp src/line_bounds.cpp src/escape_set.cpp
    src/resistance_set.cpp src/split.cpp src/opening.cpp src/seed.cpp
    src/cycles.cpp src/lance.cpp src/lance_file.cpp src/diagonal.cpp
    src/parallel_rays.cpp src/rook_return.cpp src/gold_relay.cpp src/horse.cpp src/shuttle.cpp)
target_compile_features(toki PRIVATE cxx_std_20)
target_link_libraries(toki PRIVATE Threads::Threads)
target_compile_options(toki PRIVATE -Wall -Wextra)
if(TOKI_AVX2)
    target_compile_options(toki PRIVATE -mavx2)
endif()
if(TOKI_NATIVE)
    target_compile_options(toki PRIVATE -march=native)
endif()
if(WIN32)
    # A single .exe can be registered on a machine without MinGW.
    target_link_options(toki PRIVATE -static -Wl,--stack,33554432)
    option(TOKI_CP932 "Encode Japanese info strings for Windows Shogidokoro" ON)
    if(TOKI_CP932)
        target_compile_definitions(toki PRIVATE TOKI_CP932)
    endif()
endif()

include(CTest)
if(BUILD_TESTING)
    find_package(Python3 COMPONENTS Interpreter QUIET)
    if(Python3_Interpreter_FOUND)
        add_test(NAME usi COMMAND "${Python3_EXECUTABLE}" "${CMAKE_CURRENT_SOURCE_DIR}/tests/usi.py"
                 $<TARGET_FILE:toki> $<IF:$<BOOL:${TOKI_CP932}>,cp932,utf-8>)
    endif()
endif()
