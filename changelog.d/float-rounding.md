- Floating-point rounding proved: `Englib.Core.Float` defines the binary formats (`binary16`,
  `binary32`, `binary64`) and rounding to nearest, ties to even, as an exact function on
  fractions, with subnormal numbers and overflow, and proves that it gives the nearest number of
  the format, the error model `|fl(x) − x| ≤ u|x| + η` and no overflow below the largest finite
  number. The model the `relu-float-bounds` checker relies on is now a theorem
  (`NeuralNet.rounds_roundRaw`). Tested against Python's correctly rounded doubles.
