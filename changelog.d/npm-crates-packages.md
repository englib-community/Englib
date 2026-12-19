- npm and crates.io packages: `@englib/cert` and `englib-cert` (the TypeScript and Rust helpers
  that write and check certificates), `@englib/check` and `englib-check` (the native checker,
  through one package or crate per platform holding the program of the GitHub release, checked
  against its SHA-256). `packages/stage.py` builds them from a release's archives;
  `.github/workflows/npm.yml` and `crates.yml` test them on every platform and publish them when
  the GitHub release is published. The TypeScript helper now finds `@englib/check` by itself.
