- One-file helpers to write and check certificates from C++ (`examples/cpp/englib.hpp`), Fortran
  (`englib.f90`), Java (`englib/Englib.java`), Rust (`src/englib.rs`, with a `json!` macro) and
  TypeScript (`englib.ts`): a certificate is nested JSON with exact fractions `q(n, d)` (floats
  are refused), and `check` runs the local checker or the container image and returns the
  verdict. Each comes with a `noise_dose` example (US 29 CFR 1910.95, the certificate of
  `noise_dose_certificate` in Python), run in CI by `examples/run_all.sh`.
