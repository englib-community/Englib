/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.Margin.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Factor of safety and margin

## Main definitions

* `Margin.factor`: capacity over demand.
* `Margin.margin`: factor minus one.
* `Margin.utilization`: demand over capacity.

## Main statements

* `Margin.margin_nonneg_iff`: **the margin is not negative exactly when the demand is within the
  capacity**.
* `Margin.utilization_le_one_iff`: same with the utilization.
* `Margin.partial_iff`: with a load factor `γF` and a resistance factor `γM`, the check holds
  exactly
  when the global factor reaches `γF γM`.

## Implementation notes

The values of the factors come from the code of each country; Englib keeps them as parameters.

## Tags

factor of safety, margin of safety, utilization, partial factors

## Summary

- Contents: factor of safety and margin
- Results: **margin ≥ 0 exactly when the demand is within the capacity**; partial factors multiply

## Field

ANZSRC 2020 `401003`
-/

@[expose] public section

namespace Englib

namespace Margin

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Factor of safety: capacity `C` over demand `D`. -/
def factor (C D : K) : K := C / D

/-- The checker's `factorQ` (over `ℚ`, in `Defs`) is `factor`. -/
theorem factorQ_eq (C D : ℚ) :
    factorQ C D = factor C D := rfl

/-- Margin of safety. -/
def margin (C D : K) : K := factor C D - 1

/-- The checker's `marginQ` (over `ℚ`, in `Defs`) is `margin`. -/
theorem marginQ_eq (C D : ℚ) :
    marginQ C D = margin C D := by simp only [marginQ, margin, factorQ_eq]

/-- Utilization: demand over capacity. -/
def utilization (C D : K) : K := D / C

/-- The checker's `utilizationQ` (over `ℚ`, in `Defs`) is `utilization`. -/
theorem utilizationQ_eq (C D : ℚ) :
    utilizationQ C D = utilization C D := rfl

/-- **The margin is not negative exactly when the demand is within the capacity.** -/
theorem margin_nonneg_iff {C D : K} (hD : 0 < D) : 0 ≤ margin C D ↔ D ≤ C := by
  unfold margin factor
  rw [sub_nonneg, le_div_iff₀ hD, one_mul]

/-- Same with the utilization. -/
theorem utilization_le_one_iff {C D : K} (hC : 0 < C) : utilization C D ≤ 1 ↔ D ≤ C := by
  unfold utilization
  rw [div_le_one hC]

/-- Partial factors multiply. -/
theorem partial_iff {C D γF γM : K} (hD : 0 < D) (hM : 0 < γM) :
    γF * D ≤ C / γM ↔ γF * γM ≤ factor C D := by
  unfold factor
  rw [le_div_iff₀ hM, le_div_iff₀ hD]
  constructor <;> intro h <;> linarith

end Margin

end Englib
