# englib-check

The [Englib](https://englib-community.github.io/Englib/) certificate checker, compiled to a native
program for your platform: it checks certificates written by any program (exact fractions in JSON)
against theorems proved in Lean, and needs no Lean, Mathlib or container to run. There is a program
for Linux (x86_64, aarch64), macOS (arm64) and Windows (x86_64); Cargo downloads only the one for
your target.

```bash
cargo install englib-check                     # the command, used by the crate englib-cert
englib-check --json my_certificate.json         # exit status 0 verified, 1 rejected, 2 usage error
```

As a library, `englib_check::path()` gives the path of the program, to run it yourself.

The program is the one attached to the GitHub release of the same version, checked against its
SHA-256. A proved certificate means the stated model and data meet the check of its kind, not
that a real object is safe: see DISCLAIMER.md in the repository.
