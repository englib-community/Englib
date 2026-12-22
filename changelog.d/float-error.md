- New module `Englib.Core.Float.Error`: proved bounds on the rounding errors of common
  algorithms in floating point, on the model of rounding proved for IEEE 754 rounding to
  nearest: sums in any order and grouping (moved from the neural network module, which now uses
  it), sums of rounded terms such as dot products, Horner's rule with or without fused
  multiply-add, and the residual of each step of a triangular solve. `Fmt` (the error model of
  a format: `binary16`, `binary32`, `binary64`) moved from `Englib.NeuralNet` to `Englib.Float`.
- New kind `float-error-bound`: every run of a sum, a dot product or Horner's rule on given
  inputs, in `binary16`, `binary32` or `binary64` rounding to nearest, is within a bound of the
  exact result, whatever the order of the sums and with or without fused multiply-add. The
  checker evaluates the proved a priori bound; it needs no computed result.
