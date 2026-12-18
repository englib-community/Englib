/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.UncertaintyBudget.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Uncertainty budgets of a measurement

A measurement is never exact. Each *source* of error (the reference it was calibrated against,
the instrument's resolution, the room temperature, the operator) adds a *standard uncertainty*
`uᵢ`, scaled by how much the result depends on it (its *sensitivity* `cᵢ`). For independent
sources the combined standard uncertainty is `u = √(Σ (cᵢ uᵢ)²)`, and the *expanded* uncertainty
is `U = k u`, with a *coverage factor* `k` (2 is the common choice, for about 95%). This is the
usual method of the GUM (JCGM 100).

The check: `U` is at most the uncertainty the measurement needs. It is made on squares
(`k² Σ (cᵢ uᵢ)² ≤ U_max²`), so it stays exact.

## Main definitions

* `UncertaintyBudget.sumSq`: `Σ (cᵢ uᵢ)²`.
* `UncertaintyBudget.Check`: `k² Σ (cᵢ uᵢ)² ≤ U_max²`, with `k ≥ 0` and `U_max ≥ 0`.

## Main statements

* `UncertaintyBudget.expanded_le`: **`k √(Σ (cᵢ uᵢ)²) ≤ U_max`.**

## Implementation notes

Independent sources only (no correlation terms), and a linear model around the measured value.

## Tags

measurement uncertainty, GUM, uncertainty budget, calibration, coverage factor

## Summary

- Contents: measurement uncertainty budgets (GUM)
- Results: **expanded uncertainty within the limit, exactly**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.UncertaintyBudget

open Finset

/-- `Σ (cᵢ uᵢ)²` over `n` sources. -/
def sumSq {n : ℕ} (c u : Fin n → ℚ) : ℚ := ∑ i, (c i * u i) ^ 2

/-- The checker's `sumSqQ` (over `ℚ`, in `Defs`) is `sumSq`. -/
theorem sumSqQ_eq {n : ℕ} (c u : Fin n → ℚ) :
    sumSqQ c u = sumSq c u := by simp only [sumSqQ, sumSq, Fin.sum_ofFn]

/-- **The exact check**: `k² Σ (cᵢ uᵢ)² ≤ U_max²`, with `k` and `U_max` not negative. -/
def Check {n : ℕ} (c u : Fin n → ℚ) (k Umax : ℚ) : Prop :=
  0 ≤ k ∧ 0 ≤ Umax ∧ k ^ 2 * sumSq c u ≤ Umax ^ 2

/-- The checker's `CheckQ` (over `ℚ`, in `Defs`) is `Check`. -/
theorem CheckQ_eq {n : ℕ} (c u : Fin n → ℚ) (k Umax : ℚ) :
    CheckQ c u k Umax = Check c u k Umax :=
  by simp only [CheckQ, Check, Englib.UncertaintyBudget.sumSqQ_eq]

instance {n : ℕ} (c u : Fin n → ℚ) (k Umax : ℚ) : Decidable (Check c u k Umax) := by
  unfold Check; infer_instance

/-- The two sums are equal. -/
theorem sumSq_eq {n : ℕ} (c u : Fin n → ℚ) : sumSq c u = sumSqL c u :=
  List.sum_ofFn.symm

/-- **The loop is sound**: when it says yes, the check holds. -/
theorem check_of_checkB {n : ℕ} {c u : Fin n → ℚ} {k Umax : ℚ} (h : checkB c u k Umax = true) :
    Check c u k Umax := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, by rw [sumSq_eq]; exact h.2⟩

/-- **The expanded uncertainty `k √(Σ (cᵢ uᵢ)²)` is at most `U_max`.** -/
theorem expanded_le {n : ℕ} {c u : Fin n → ℚ} {k Umax : ℚ} (h : Check c u k Umax) :
    (k : ℝ) * Real.sqrt (sumSq c u) ≤ Umax := by
  obtain ⟨hk, hU, hle⟩ := h
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hU' : (0 : ℝ) ≤ Umax := by exact_mod_cast hU
  rw [← Real.sqrt_sq hk', ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq hU']
  apply Real.sqrt_le_sqrt
  exact_mod_cast hle

end Englib.UncertaintyBudget
