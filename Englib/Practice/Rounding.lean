/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rounding to a step

Engineers round values to a step `h` (5 mm, 0.1 kN, a standard size). The rounded value is
`h round(x / h)`.

## Main definitions

* `Rounding.toStep`.

## Main statements

* `Rounding.error_le`: **the error is at most `h / 2`**.
* `Rounding.toStep_mul`: a value already on the grid does not move.

## Implementation notes

Rounding to the nearest step. Rounding up to a safe size is `Nat.ceil`; see `Stair.risers`.

## Tags

rounding, tolerance, engineering practice

## Summary

- Contents: rounding to a step
- Results: **rounding to a step `h` moves a value by at most `h / 2`**

## Field

ANZSRC 2020 `401099`
-/

@[expose] public section

namespace Englib

namespace Rounding

/-- `x` rounded to a multiple of `h`. -/
def toStep (h x : ℚ) : ℚ := h * round (x / h)

/-- **The error is at most `h / 2`.** -/
theorem error_le {h : ℚ} (hh : 0 < h) (x : ℚ) : |toStep h x - x| ≤ h / 2 := by
  unfold toStep
  have := abs_sub_round (x / h)
  have e : h * round (x / h) - x = h * (round (x / h) - x / h) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hh, abs_sub_comm]
  calc h * |x / h - round (x / h)| ≤ h * (1 / 2) := mul_le_mul_of_nonneg_left this hh.le
    _ = h / 2 := by ring

/-- A value already on the grid does not move. -/
theorem toStep_mul {h : ℚ} (hh : h ≠ 0) (k : ℤ) : toStep h (h * k) = h * k := by
  unfold toStep
  rw [mul_div_cancel_left₀ _ hh, round_intCast]

end Rounding

end Englib
