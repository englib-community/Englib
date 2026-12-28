- MATLAB and Octave: `englib.require(certificate)` stops with an error unless a certificate (a
  struct, a file or a folder of stored proofs) is proved, `englib.check` gives the answer, and
  `englib.loadProof` reads a [stored proof](docs/stored-proofs.md) and gives a guarded function
  that only runs inside the proved ranges. They need no Python. Errors have the identifiers
  `englib:NotProven`, `englib:Disproved`, `englib:OutsideProof`, `englib:StaleProof`,
  `englib:CheckerMissing` and `englib:InvalidInput`. The checks of ordinary results
  (`englib.solve`, `englib.within`, …) work as before, with longer help, a check of their arguments
  and options, and formulas as anonymous functions. What changed for old code: a formula that is
  shown to break its limit now raises `englib:Disproved`, not `englib:NotProven`; a wrong request
  raises `englib:InvalidInput`, also with `'strict', false`; a missing Python raises
  `englib:CheckerMissing`, not `englib:bridge`; and the internal functions `englib.call`, `encode`,
  `options`, `rows` and `show` are gone from the package's own names. Tested with Octave 8.4
  and MATLAB R2021a, R2023b and R2026b.
- Prepared, not published: a MATLAB toolbox and an Octave package (`packages/stage_matlab.py`), with
  `englib.setup`, which downloads the checker of the release when the user asks for it.
- Fortran (`englib.f90`): `call require(certificate)` stops the program unless a certificate is
  proved, and a `type(proof)` reads a stored proof and checks the inputs of each call (`require`,
  `covers`; numbers, arrays and matrices of real32 and real64). With `stat` and `errmsg` they return
  instead of stopping.
- `python -m englib` answers with `failure` and, for a formula that breaks its limit,
  `counterexample`. In Python too, the environment variable `ENGLIB_CHECK` now names the checker.
