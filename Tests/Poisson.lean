/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Statistics.Poisson.Defs

/-!
# Tests: Poisson tails

`Englib.Statistics.expPartial` exactly, and `poissonCdfHi` (a certified upper bound on
`e^{−m} Σ_{i ≤ k} mⁱ / i!`) close enough to decide cases near the boundary:
`e^{−2.3026}` is `0.0999985…`, below `0.1`, and `e^{−2.3025}` is `0.1000085…`, above it
(Python's `math.exp`).
-/

open Englib.Statistics

#guard expPartial 2 3 == 1 + 2 + 2 + 4 / 3
#guard expPartial 0 5 == 1
#guard expPartial (1 / 2) 0 == 1
-- no event in 2.3026 expected: below 10%; in 2.3025: above
#guard poissonCdfHi (23026 / 10000) 0 ≤ 1 / 10
#guard !(poissonCdfHi (23025 / 10000) 0 ≤ 1 / 10)
-- at most 3 events when 7.6 are expected: 0.0553712… (Python)
#guard poissonCdfHi (76 / 10) 3 ≤ 553713 / 10000000
#guard 553712 / 10000000 ≤ poissonCdfHi (76 / 10) 3
-- the bound is never below the value at 0: e^0 = 1
#guard 1 ≤ poissonCdfHi 0 4
