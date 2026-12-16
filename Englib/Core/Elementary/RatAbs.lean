/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# The absolute value of core Lean's rationals

The checker computes without Mathlib, with core Lean's `Rat.abs`; the models state their results
with Mathlib's `|q|`. `Rat.abs_eq_abs` says that the two are the same.

## Main statements

* `Rat.abs_eq_abs`: `q.abs = |q|`.
-/

@[expose] public section

/-- `Rat.abs` (core Lean, used by the checker) is the absolute value `|q|`. -/
theorem Rat.abs_eq_abs (q : ℚ) : q.abs = |q| := by
  unfold Rat.abs
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (lt_of_not_ge h)).symm
