# Englib for CMake

The native Englib certificate checker of one release, and the helpers that write certificates
with exact numbers from C++ (`englib.hpp`) and Fortran (`englib.f90`). Each GitHub release
carries `englib-cmake-X.Y.Z.tar.gz` and its `.sha256`:

```cmake
include(FetchContent)
FetchContent_Declare(englib
  URL https://github.com/englib-community/Englib/releases/download/vX.Y.Z/englib-cmake-X.Y.Z.tar.gz
  URL_HASH SHA256=<the contents of englib-cmake-X.Y.Z.tar.gz.sha256>)
FetchContent_MakeAvailable(englib)

target_link_libraries(app PRIVATE englib::cert)            # C++17
target_link_libraries(solver PRIVATE englib::cert_fortran) # if the project enables Fortran
add_test(NAME certificates COMMAND englib::check results/cert.json)
englib_test_proofs(englib_proofs)                          # the stored proofs of a folder
```

In a program, `require` checks a certificate and fails unless it is proved, and a stored proof guards
a function, so that it only runs inside the proved ranges:

```cpp
#include "englib.hpp"

const auto pump = englib::load_proof("englib_proofs/pump.json");
const auto answer = pump.guard({"flow", "vibration"}, network);   // your function of two numbers
answer(0.5f, 0.2f);                                               // else englib::OutsideProof
```

A certificate can be right and prove bad news, such as the verdict `mechanism`. As a test,
`englib::check` passes for it, with a line `WARN`; write `COMMAND englib::check --strict results/cert.json`
to make the test fail. `englib::require` in a program fails for it, unless you say that you expect it.

The proof assumes one rounding for each product and one for each sum, so compile the function with
`-ffp-contract=off`.

[Other languages](https://englib-community.github.io/Englib/other-languages.html) tells the whole
story, for Fortran too.

When the project is configured, the checker of the build machine (Linux x86_64 or aarch64,
macOS arm64, Windows x86_64) is downloaded from the release and checked against the SHA-256
written in the package, which was copied from the release; nothing is compiled. `englib::check`
is that program, and `englib::check()` in C++ or `check()` in Fortran run it unless
`ENGLIB_CHECK` or `ENGLIB_HOME` name another. The path points into the build folder: a program
copied to another machine runs `englib-check` from its PATH instead.

- `-DENGLIB_CHECK_EXECUTABLE=PATH`: use a checker already on this machine, no download.
- `-DENGLIB_ARCHIVES=DIR`: a folder holding the release's archives, for builds without network
  access (they are checked against the same SHA-256).

The helpers run the checker with POSIX commands, so they need Linux or macOS; on Windows only
`englib::check` is available. A proved certificate means the stated model and data meet the
check of its kind, not that a real object is safe (`DISCLAIMER.md`).
