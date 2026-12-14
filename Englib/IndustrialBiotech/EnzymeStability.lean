/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Enzyme stability

An enzyme losing activity at the first-order rate `k` keeps `A₀ e^(−k t)` after the time `t`.
It never has less at an earlier time.

## Main definitions

* `EnzymeStability.activity`.

## Main statements

* `EnzymeStability.activity_anti`: **activity never grows back**: earlier, at least as much.

## Implementation notes

First-order inactivation at one temperature; many enzymes decay in several phases, and the rate
depends on the conditions measured.

## Tags

enzyme, thermal inactivation, half-life, biocatalysis

## Summary

- Contents: activity left after a time
- Results: **earlier, at least as much activity**

## Field

ANZSRC 2020 `310601`
-/

@[expose] public section

namespace Englib

namespace EnzymeStability

/-- Activity left: initial `A₀`, rate `k` (1/h), time `t` (h). -/
noncomputable def activity (A₀ k t : ℝ) : ℝ := A₀ * Real.exp (-(k * t))

/-- **Earlier, at least as much activity.** -/
theorem activity_anti {A₀ k t t' : ℝ} (hA : 0 ≤ A₀) (hk : 0 ≤ k) (h : t' ≤ t) :
    activity A₀ k t ≤ activity A₀ k t' := by
  unfold activity
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.2
  nlinarith

end EnzymeStability

end Englib
