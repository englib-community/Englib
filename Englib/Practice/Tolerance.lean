/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Stacks of tolerances

## Main definitions

* `Tolerance.worst`: sum of the tolerances; `Tolerance.rss`: root of the sum of their squares.

## Main statements

* `Tolerance.rss_le_worst`: **the statistical stack is never larger than the worst case**.
* `Tolerance.le_rss`: nor smaller than any single tolerance.

## Implementation notes

`rss` is a common estimate that assumes independent, random errors centred on zero: **only the
worst case is a bound**.

## Tags

tolerance, stack-up, design

## Summary

- Contents: stacks of tolerances
- Results: statistical stack ≤ worst case

## Field

ANZSRC 2020 `401001`
-/

@[expose] public section

open Finset

namespace Englib

namespace Tolerance

variable {n : ℕ}

/-- Worst case: all errors add up. -/
def worst (t : Fin n → ℝ) : ℝ := ∑ i, t i

/-- Statistical estimate: root of the sum of squares. -/
noncomputable def rss (t : Fin n → ℝ) : ℝ := √(∑ i, t i ^ 2)

/-- **The statistical stack is never larger than the worst case.** -/
theorem rss_le_worst {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) : rss t ≤ worst t := by
  have h0 : 0 ≤ worst t := sum_nonneg fun i _ => ht i
  rw [rss, ← Real.sqrt_sq h0]
  exact Real.sqrt_le_sqrt (sum_sq_le_sq_sum_of_nonneg fun i _ => ht i)

/-- **Nor smaller than any single tolerance.** -/
theorem le_rss {t : Fin n → ℝ} (i : Fin n) : t i ≤ rss t :=
  (le_abs_self _).trans (Real.abs_le_sqrt
    (single_le_sum (f := fun j => t j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)))

end Tolerance

end Englib
