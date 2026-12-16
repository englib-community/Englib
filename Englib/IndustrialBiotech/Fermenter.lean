/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.IndustrialBiotech.Fermenter.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Batch fermenter productivity

A batch makes the product `P` in the time `t`; cleaning and filling take `t₀`. The productivity is
`P / (t + t₀)`.

## Main definitions

* `Fermenter.productivity`.

## Main statements

* `Fermenter.productivity_anti`: **a shorter turnaround raises the productivity**.
* `Fermenter.year`: the output over a time `T` is the productivity times `T`.

## Implementation notes

Whole batches only.

## Tags

industrial biotechnology, fermentation, productivity

## Summary

- Contents: productivity of batch fermenters
- Results: **a shorter turnaround between batches raises the productivity**

## Field

ANZSRC 2020 `310699`
-/

@[expose] public section

namespace Englib

namespace Fermenter

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Productivity (product per time). -/
def productivity (P t t₀ : K) : K := P / (t + t₀)

/-- The checker's `productivityQ` (over `ℚ`, in `Defs`) is `productivity`. -/
theorem productivityQ_eq (P t t₀ : ℚ) :
    productivityQ P t t₀ = productivity P t t₀ := rfl

/-- **A shorter turnaround raises the productivity.** -/
theorem productivity_anti {P t t₀ t₁ : K} (hP : 0 ≤ P) (ht : 0 < t + t₀) (h : t₀ ≤ t₁) :
    productivity P t t₁ ≤ productivity P t t₀ :=
  div_le_div_of_nonneg_left hP ht (by linarith)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `n` batches in the time `n (t + t₀)` give `n P`. -/
theorem year {P t t₀ : K} (h : t + t₀ ≠ 0) (n : K) :
    productivity P t t₀ * (n * (t + t₀)) = n * P := by
  unfold productivity
  field_simp

end Fermenter

end Englib
