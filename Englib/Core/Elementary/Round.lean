/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Round.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor

/-!
# Rounding to the nearest integer without Mathlib: it is Mathlib's

## Main statements

* `Englib.roundQ_eq`: `roundQ x = round x`.
-/

@[expose] public section

namespace Englib

/-- **The checker's `roundQ` is Mathlib's `round`.** -/
theorem roundQ_eq (x : ℚ) : roundQ x = round x := by
  rw [round_eq]
  rfl

end Englib
