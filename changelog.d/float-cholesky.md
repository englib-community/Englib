- `float-error-bound`: algorithm `"cholesky"`, the rounding error of `A x = b` (`A` symmetric
  positive definite) solved by Cholesky's method `A = L Lᵀ`, square roots correctly rounded, and
  the two substitutions, against the exact solution. The exact factors are not fractions: the
  checker follows a reference computation in fractions, rounded to about 64 bits, and adds the
  distance from its solution to the exact one (`Float.cholErrUp_spec`,
  `VerifiedFloatErrorBound.cholesky`).
