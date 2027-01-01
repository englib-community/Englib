/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Statistics.Hoeffding.Defs

/-!
# Tests: bounds on a mean from samples

Rounding to the grid, the partial sums of the exponential series and the whole check.
-/

open Englib.Statistics.Hoeffding

#guard place 0 1 0 == 0
#guard place 0 1 1 == gridSteps
#guard place (-1) 1 0 == gridSteps / 2
#guard place 0 3 1 == 1431655766
#guard meanUp 0 1 [0, 1] == ((1 : Rat) / 2)
#guard reaches 1 2 seriesTerms 0 1 0
#guard !reaches 1 3 seriesTerms 0 1 0
#guard !reaches 0 2 seriesTerms 0 1 0
-- 200 samples of average 3/8: ln 20 needs a gap of 0.0865...
#guard shows 0 1 ((47 : Rat) / 100) ((1 : Rat) / 20)
  ((List.replicate 100 [((1 : Rat) / 4), ((1 : Rat) / 2)]).flatten)
#guard !shows 0 1 ((46 : Rat) / 100) ((1 : Rat) / 20)
  ((List.replicate 100 [((1 : Rat) / 4), ((1 : Rat) / 2)]).flatten)
#guard !shows 0 1 1 ((1 : Rat) / 20) []
