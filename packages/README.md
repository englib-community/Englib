# Language packages

The packages that bring the native checker and the certificate helpers to other languages than
Python (`python/`). Each holds the program of the GitHub release of its version, checked against
the SHA-256 published with it; nothing here builds the checker.

- `npm/`: `@englib/check` (finds the package of the platform), `@englib/cert` (compiled from
  `examples/typescript/englib.ts`). The platform packages are written by `stage.py`.
- `cargo/`: `englib-check` (library and command), `englib-cert` (from
  `examples/rust/src/englib.rs`). The platform crates are written by `stage.py`.
- `maven/`: `io.github.englib-community:englib-check` (`check/`, with one classifier jar per
  platform) and `englib-cert` (from `examples/java/englib/Englib.java`), built with their POMs,
  sources, javadoc, checksums and signatures by `maven/build.py`; `maven/README.md` is its guide.
- `cmake/`: the CMake package `englib-cmake-X.Y.Z.tar.gz`, attached to each GitHub release:
  `englib::check` (the checker of the build machine, downloaded when the project is configured
  and checked against the SHA-256 written in the package), `englib::cert` (from
  `examples/cpp/englib.hpp`) and `englib::cert_fortran` (from `examples/fortran/englib.f90`).
- `fpm/`: the Fortran helper as an fpm package (the manifest is `fpm.toml` at the root, as git
  dependencies need it); fpm brings no program, so the checker comes from another package.

The versions here are `0.0.0`: `python3 packages/stage.py --version X.Y.Z --archives DIR --out
OUT` writes the packages of release X.Y.Z from its archives (`scripts/release_archives.sh`
downloads them). `.github/workflows/npm.yml`, `crates.yml`, `maven.yml` and `cmake.yml` do this,
test the packages on each platform and publish them when the GitHub release is published
(`cmake.yml` attaches the CMake package to the release).
