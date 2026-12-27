# Englib for fpm

The Fortran helper `englib.f90` (write certificates with exact numbers, run the checker) as a
package of the Fortran Package Manager. The manifest is `fpm.toml` at the root of the
repository, which fpm needs for a git dependency; `src/englib.f90` links to
`examples/fortran/englib.f90`. In your `fpm.toml`:

```toml
[dependencies]
englib = { git = "https://github.com/englib-community/Englib", tag = "vX.Y.Z" }
```

then `use englib`: `call require(cert)` stops the program unless a certificate is proved, and a
`type(proof)` checks the inputs of a function that was proved once (see the comments at the top of
`englib.f90`). fpm does not download
programs, so the checker comes from elsewhere: `pip install englib-check`, the archive of the
GitHub release, or the CMake package (`packages/cmake`), which holds both. `check()` runs the
program in `ENGLIB_CHECK`, else `ENGLIB_HOME/scripts/englib-check`, else `englib-check` on the
PATH. It needs gfortran, flang or ifx (128-bit integers) on Linux or macOS.
