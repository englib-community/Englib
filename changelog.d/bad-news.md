- **A right certificate that proves bad news no longer passes in silence** in C++, Rust, Java and TypeScript, as
  already in Python, MATLAB/Octave and Fortran: `require` (`assertProved`) fails for a verdict such as `ALARM` or
  `mechanism`, unless this verdict is stated: `englib::require(cert, englib::Verdict{"mechanism"})`,
  `require_verdict(&cert, "mechanism")`, `require(cert, "mechanism")`,
  `assertProved(cert, { verdict: "mechanism" })`.
- Three more verdicts count as bad news in all languages: `k-bounded` (the bounds of k have 1 between them),
  `passive-with-shortage`, and `unsat-over-reals` (a property of floating-point numbers, shown for real numbers
  only). `docs/verdicts.json` lists every verdict as good or bad news, with the reasons.
