- C++ and Fortran packages: each GitHub release carries the CMake package
  `englib-cmake-X.Y.Z.tar.gz` (for `FetchContent`), which downloads the native checker of the
  build machine when a project is configured, checks it against the release's SHA-256, and gives
  `englib::check`, `englib::cert` (C++) and `englib::cert_fortran` (Fortran). The Fortran helper
  is also an fpm package (`fpm.toml` at the root, as a git dependency). `englib.hpp` and
  `englib.f90` run the checker named at build time (`ENGLIB_CHECK_PROGRAM`, `built_check`)
  before looking on the PATH.
