- The native checker for every user: `.github/workflows/checker.yml` builds it for Linux
  (x86-64 and ARM, any distribution with glibc 2.17 or later) and macOS (Apple silicon), checks
  every example certificate with each build, attaches `englib-check-VERSION-PLATFORM.tar.xz`
  to the release and publishes the Python package `englib-check` (platform wheels holding the
  program). `pip install "englib-cert[check]"` installs it, and `englib_cert.check` (so also the
  one-line checks of `englib`) then uses it: no Lean, Mathlib or container needed, and a check
  starts in milliseconds instead of 2 s. The stripped program is a few MB (see
  `light-default.md`).
- `scripts/englib-check` runs the Lean of its checkout, whatever directory it is called from
  (before, elan picked the toolchain of the current directory, and the check failed when it
  differed).
- The macOS build runs on `macos-15`: GitHub no longer runs `macos-14` jobs.
