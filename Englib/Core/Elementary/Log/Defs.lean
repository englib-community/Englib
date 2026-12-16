/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Exact bounds of logarithms: definitions

The definitions of `Englib.Core.Elementary.Log` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace LogBounds

/-- Lower bound of `log 2` (Mathlib, `Real.log_two_gt_d9`). -/
def log2lo : Rat := 6931471803 / 10000000000

/-- Upper bound of `log 2` (Mathlib, `Real.log_two_lt_d9`). -/
def log2hi : Rat := 6931471808 / 10000000000

/-- `q = 2 ^ k * m` with `m = q / 2 ^ k`; `x = 1 - m`. -/
def gap (q : Rat) (k : Int) : Rat := 1 - q / 2 ^ k

end LogBounds

end Englib
