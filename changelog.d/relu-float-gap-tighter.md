- **Tighter `relu-float-gap`**: the rounding of a row's sums is bounded with the larger of the
  totals of its positive and of its negative terms instead of their sum
  (`NeuralNet.tsum_errPN`: every partial sum, in any order, is at most that in magnitude). The
  values as run are also kept in a propagated box, at least `0` after ReLU, and after ReLU a gap
  is at most the larger upper bound of the two values. On the example network in `binary16` the
  proved gap drops by about a quarter (from 56 to 41 times the largest gap seen at random
  inputs). Every gap is at most the earlier one, so certificates accepted before still are
  (checked by the tests, not a Lean theorem).
- New example: `valid_relu_float_gap_binary16_tighter.json`, a gap the earlier checker refused.
