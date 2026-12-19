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
  sources, javadoc, checksums and signatures by `maven/build.py`.

The versions here are `0.0.0`: `python3 packages/stage.py --version X.Y.Z --archives DIR --out
OUT` writes the packages of release X.Y.Z from its archives (`scripts/release_archives.sh`
downloads them). `.github/workflows/npm.yml`, `crates.yml` and `maven.yml` do this, test the packages on each
platform and publish them when the GitHub release is published.
