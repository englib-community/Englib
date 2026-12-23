- `float-error-bound`: algorithm `"lu"`, the solution of `A x = b` by LU factorization without
  pivoting and the two substitutions; every unknown within the bound of an exact solution,
  checked to solve `A x = b` (`VerifiedFloatErrorBound.lu`). The checker follows the program
  step by step with exact values and error bounds (`Float.slpRun_spec`), a method that also
  serves other factorizations.
