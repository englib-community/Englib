# The Englib CMake package: the native certificate checker of one GitHub release and the
# helpers that write certificates from C++ (englib.hpp) and Fortran (englib.f90).
#
#   include(FetchContent)
#   FetchContent_Declare(englib
#     URL https://github.com/englib-community/Englib/releases/download/vX.Y.Z/
#         englib-cmake-X.Y.Z.tar.gz        (one line, no spaces)
#     URL_HASH SHA256=...)                 # from the .sha256 file published next to it
#   FetchContent_MakeAvailable(englib)
#   target_link_libraries(app PRIVATE englib::cert)           # C++
#   target_link_libraries(app PRIVATE englib::cert_fortran)   # Fortran, if the project enables it
#   add_test(NAME certificates COMMAND englib::check cert.json)
#   englib_test_proofs(englib_proofs)     # a test: the checker proves the stored proofs again
#
# At configure time the archive of the checker for the build machine is downloaded from the
# release of the same version and checked against the SHA-256 written in checksums.cmake (the
# ones published with the release); nothing is compiled. Options:
#   ENGLIB_CHECK_EXECUTABLE  a checker already on this machine: no download;
#   ENGLIB_ARCHIVES          a folder holding the release's archives (offline builds); they are
#                            checked against the same SHA-256.
# The checker is the one of the build machine (Linux x86_64 and aarch64, macOS arm64, Windows
# x86_64). englib.hpp and englib.f90 run it with POSIX commands, so they need Linux or macOS.
# A proved certificate means the stated model and data meet the check of its kind, not that a
# real object is safe. See DISCLAIMER.md.

cmake_minimum_required(VERSION 3.21)
project(Englib VERSION 0.0.0 LANGUAGES NONE)

include("${CMAKE_CURRENT_LIST_DIR}/checksums.cmake")

set(ENGLIB_CHECK_EXECUTABLE "" CACHE FILEPATH
    "An Englib checker already on this machine (otherwise the release's is downloaded)")
set(ENGLIB_ARCHIVES "" CACHE PATH
    "A folder holding the release's checker archives (otherwise they are downloaded)")

# The platform names of the release's archives (.github/workflows/checker.yml).
set(_englib_cpu "${CMAKE_HOST_SYSTEM_PROCESSOR}")
string(TOLOWER "${_englib_cpu}" _englib_cpu)
if(_englib_cpu MATCHES "^(x86_64|amd64)$")
  set(_englib_cpu x86_64)
elseif(_englib_cpu MATCHES "^(aarch64|arm64)$")
  set(_englib_cpu arm64)
endif()
set(_englib_platform "")
if(CMAKE_HOST_SYSTEM_NAME STREQUAL "Linux" AND _englib_cpu STREQUAL "x86_64")
  set(_englib_platform linux-x86_64)
elseif(CMAKE_HOST_SYSTEM_NAME STREQUAL "Linux" AND _englib_cpu STREQUAL "arm64")
  set(_englib_platform linux-aarch64)
elseif(CMAKE_HOST_SYSTEM_NAME STREQUAL "Darwin" AND _englib_cpu STREQUAL "arm64")
  set(_englib_platform macos-arm64)
elseif(CMAKE_HOST_SYSTEM_NAME STREQUAL "Windows" AND _englib_cpu STREQUAL "x86_64")
  set(_englib_platform windows-x86_64)
endif()

set(_englib_check "")
if(ENGLIB_CHECK_EXECUTABLE)
  if(NOT EXISTS "${ENGLIB_CHECK_EXECUTABLE}")
    message(FATAL_ERROR "Englib: ENGLIB_CHECK_EXECUTABLE ${ENGLIB_CHECK_EXECUTABLE} is missing")
  endif()
  set(_englib_check "${ENGLIB_CHECK_EXECUTABLE}")
elseif(NOT _englib_platform OR NOT DEFINED ENGLIB_SHA256_${_englib_platform})
  message(WARNING "Englib: no checker of release ${PROJECT_VERSION} for "
          "${CMAKE_HOST_SYSTEM_NAME} ${CMAKE_HOST_SYSTEM_PROCESSOR}; englib::check is not "
          "defined and the helpers run englib-check from the PATH (set "
          "ENGLIB_CHECK_EXECUTABLE to a checker built with Lean)")
else()
  set(_englib_name "englib-check-${PROJECT_VERSION}-${_englib_platform}")
  set(_englib_hash "${ENGLIB_SHA256_${_englib_platform}}")
  set(_englib_archive "${CMAKE_CURRENT_BINARY_DIR}/${_englib_name}.tar.xz")
  if(ENGLIB_ARCHIVES)
    set(_englib_archive "${ENGLIB_ARCHIVES}/${_englib_name}.tar.xz")
    if(NOT EXISTS "${_englib_archive}")
      message(FATAL_ERROR "Englib: ${_englib_archive} is missing")
    endif()
  elseif(NOT EXISTS "${_englib_archive}")
    message(STATUS "Englib: downloading ${_englib_name}.tar.xz")
    file(DOWNLOAD "${ENGLIB_RELEASE_URL}/${_englib_name}.tar.xz" "${_englib_archive}.part"
         EXPECTED_HASH SHA256=${_englib_hash} TLS_VERIFY ON STATUS _englib_status)
    list(GET _englib_status 0 _englib_code)
    if(NOT _englib_code EQUAL 0)
      file(REMOVE "${_englib_archive}.part")
      message(FATAL_ERROR "Englib: download of ${_englib_name}.tar.xz failed: "
              "${_englib_status} (set ENGLIB_ARCHIVES to a folder holding it)")
    endif()
    file(RENAME "${_englib_archive}.part" "${_englib_archive}")
  endif()
  file(SHA256 "${_englib_archive}" _englib_got)
  if(NOT _englib_got STREQUAL _englib_hash)
    message(FATAL_ERROR "Englib: ${_englib_archive} has SHA-256 ${_englib_got}, not the "
            "release's ${_englib_hash}")
  endif()
  set(_englib_dir "${CMAKE_CURRENT_BINARY_DIR}/checker")
  file(REMOVE_RECURSE "${_englib_dir}")
  file(ARCHIVE_EXTRACT INPUT "${_englib_archive}" DESTINATION "${_englib_dir}")
  if(_englib_platform STREQUAL "windows-x86_64")
    set(_englib_check "${_englib_dir}/${_englib_name}/englib-check.exe")
  else()
    set(_englib_check "${_englib_dir}/${_englib_name}/englib-check")
  endif()
  if(NOT EXISTS "${_englib_check}")
    message(FATAL_ERROR "Englib: no program ${_englib_check} in the archive")
  endif()
  message(STATUS "Englib: checker ${_englib_check}")
endif()

if(_englib_check)
  add_executable(englib::check IMPORTED GLOBAL)
  set_target_properties(englib::check PROPERTIES IMPORTED_LOCATION "${_englib_check}")
endif()

# englib_test_proofs(FOLDER): adds the CTest test FOLDER, which runs the checker on the
# certificates of the stored proofs in a folder (docs/stored-proofs.md in the repository). That
# the proofs agree with these certificates is checked when a program loads them.
function(englib_test_proofs folder)
  if(NOT TARGET englib::check)
    message(FATAL_ERROR "englib_test_proofs: there is no checker for this machine")
  endif()
  get_filename_component(_folder "${folder}" ABSOLUTE)
  file(GLOB _certificates CONFIGURE_DEPENDS "${_folder}/*.cert.json")
  if(NOT _certificates)
    message(FATAL_ERROR "englib_test_proofs: no stored proof in ${_folder}")
  endif()
  add_test(NAME "${folder}" COMMAND englib::check ${_certificates})
endfunction()

# C++: the header, with the checker as the default program of englib::check().
add_library(englib_cert INTERFACE)
add_library(englib::cert ALIAS englib_cert)
target_include_directories(englib_cert INTERFACE "${CMAKE_CURRENT_LIST_DIR}/include")
target_compile_features(englib_cert INTERFACE cxx_std_17)
if(_englib_check)
  target_compile_definitions(englib_cert INTERFACE "ENGLIB_CHECK_PROGRAM=\"${_englib_check}\"")
endif()

# Fortran: the module, compiled only if the project enables Fortran; this copy holds the
# checker's path in its constant built_check.
get_property(_englib_languages GLOBAL PROPERTY ENABLED_LANGUAGES)
if("Fortran" IN_LIST _englib_languages)
  file(READ "${CMAKE_CURRENT_LIST_DIR}/fortran/englib.f90" _englib_f90)
  set(_englib_line "  character(*), parameter :: built_check = ''")
  string(FIND "${_englib_f90}" "${_englib_line}" _englib_at)
  if(_englib_at EQUAL -1)
    message(FATAL_ERROR "Englib: no constant built_check in fortran/englib.f90")
  endif()
  if(_englib_check MATCHES "'")
    message(FATAL_ERROR "Englib: the checker's path holds a quote: ${_englib_check}")
  endif()
  # One literal per 60 characters, joined with //, so no line exceeds Fortran's 132.
  set(_englib_value "''")
  if(_englib_check)
    set(_englib_value "")
    string(LENGTH "${_englib_check}" _englib_n)
    set(_englib_i 0)
    while(_englib_i LESS _englib_n)
      string(SUBSTRING "${_englib_check}" ${_englib_i} 60 _englib_piece)
      if(_englib_value)
        string(APPEND _englib_value " // &\n    ")
      endif()
      string(APPEND _englib_value "'${_englib_piece}'")
      math(EXPR _englib_i "${_englib_i} + 60")
    endwhile()
  endif()
  string(REPLACE "${_englib_line}"
         "  character(*), parameter :: built_check = &\n    ${_englib_value}"
         _englib_f90 "${_englib_f90}")
  # Rewritten only when it changes, so a new configure does not recompile it.
  set(_englib_out "${CMAKE_CURRENT_BINARY_DIR}/fortran/englib.f90")
  file(WRITE "${_englib_out}.new" "${_englib_f90}")
  file(COPY_FILE "${_englib_out}.new" "${_englib_out}" ONLY_IF_DIFFERENT)
  file(REMOVE "${_englib_out}.new")
  add_library(englib_cert_fortran STATIC "${CMAKE_CURRENT_BINARY_DIR}/fortran/englib.f90")
  add_library(englib::cert_fortran ALIAS englib_cert_fortran)
  set_target_properties(englib_cert_fortran PROPERTIES
    Fortran_MODULE_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}/modules")
  target_include_directories(englib_cert_fortran INTERFACE "${CMAKE_CURRENT_BINARY_DIR}/modules")
endif()
