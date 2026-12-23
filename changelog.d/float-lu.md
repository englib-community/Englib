- `float-error-bound`: algorithm `"lu"`, the solution of `A x = b` by LU factorization without
  pivoting and the two substitutions; every unknown within the bound of an exact solution,
  checked to solve `A x = b` (`VerifiedFloatErrorBound.lu`). The checker follows the program
  step by step with exact values and error bounds (`Float.slpRun_spec`), a method that also
  serves other factorizations.
- `float-error-bound`: algorithm `"ldlt"`, the solution of `A x = b`, `A` symmetric, by
  `L D Lᵀ` factorization and the three substitutions (`VerifiedFloatErrorBound.ldlt`), on the
  same method (`Float.progErrUp_spec`).
