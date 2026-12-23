- `float-error-bound` bounds the rounding error of a formula (`algorithm: "formula"`): a program
  of additions, subtractions, products, quotients, fused multiply-adds, square roots and
  negations on given inputs. A step whose operands are exact and whose exact result is a number
  of the format adds no error (every IEEE 754 rounding keeps it, `Float.roundDirRaw_of_isExact`),
  so a subtraction of nearby numbers is seen to be exact; on a needle-like triangle, Kahan's
  formula for the area gets a bound of `5.6e-15` and Heron's `3.2e-6`
  (`Englib.Core.Float.Expr`, `Float.exprErrUp_spec`). The Python producer takes `inputs` and
  `program`.
