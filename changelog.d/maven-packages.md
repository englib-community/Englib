- Maven Central packages: `io.github.englib-community:englib-cert` (the Java helper that writes
  and checks certificates) and `englib-check` (the class `englib.check.EnglibCheck`, with one
  classifier jar per platform, `linux-x86_64`, `linux-aarch64` and `macos-arm64`, holding the
  program of the GitHub release; it is copied to a cache folder at first use and checked
  against its SHA-256). `packages/maven/build.py` builds them; `.github/workflows/maven.yml`
  tests them on every platform and uploads them when the GitHub release is published. The Java
  helper now finds `englib-check` on the class path by itself.
