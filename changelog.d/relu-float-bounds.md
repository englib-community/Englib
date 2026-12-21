- New kind `relu-float-bounds`: bounds on the outputs of a ReLU network run in floating point
  (`binary16`, `binary32` or `binary64`, rounding to nearest), with its sums in any order and
  grouping, with or without fused multiply-add, and no overflow
  (`Englib.Core.NeuralNet.Rounded`; `TSum.err` bounds the error of a floating-point sum in any
  order). Python: `relu_float_bounds`, `relu_float_bounds_certificate`; example
  `surrogate_float.py`.
