/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Environmental.Recycling.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Recycling rate

A stream of waste of mass `g` has `r` recycled. Its recycling rate is `r / g`. Two streams
together have the rate `(r₁ + r₂) / (g₁ + g₂)`.

## Main definitions

* `Recycling.rate`: `r / g`.

## Main statements

* `Recycling.rate_le_one`: at most 1 when `r ≤ g`.
* `Recycling.le_combined`: **if both streams reach `t`, the total does**.
* `Recycling.combined_le`: if both stay below `t`, the total does.

## Implementation notes

Mass only, not the quality of the recycled material.

## Tags

recycling, waste, circular economy

## Summary

- Contents: recycling rate
- Results: **if every stream recycles at least a rate `t`, so does the whole**

## Field

ANZSRC 2020 `401106`
-/

@[expose] public section

namespace Englib

namespace Recycling

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Recycling rate `r / g`. -/
def rate (r g : K) : K := r / g

/-- The checker's `rateQ` (over `ℚ`, in `Defs`) is `rate`. -/
theorem rateQ_eq (r g : ℚ) :
    rateQ r g = rate r g := rfl

/-- The rate is at most 1 when no more is recycled than generated. -/
theorem rate_le_one {r g : K} (hg : 0 < g) (h : r ≤ g) : rate r g ≤ 1 := by
  unfold rate
  rw [div_le_one hg]
  exact h

/-- **If both streams reach the rate `t`, the total does.** -/
theorem le_combined {r₁ g₁ r₂ g₂ t : K} (h₁ : 0 < g₁) (h₂ : 0 < g₂) (t₁ : t ≤ rate r₁ g₁)
    (t₂ : t ≤ rate r₂ g₂) : t ≤ rate (r₁ + r₂) (g₁ + g₂) := by
  unfold rate at *
  rw [le_div_iff₀ h₁] at t₁
  rw [le_div_iff₀ h₂] at t₂
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- If both streams stay below the rate `t`, the total does. -/
theorem combined_le {r₁ g₁ r₂ g₂ t : K} (h₁ : 0 < g₁) (h₂ : 0 < g₂) (t₁ : rate r₁ g₁ ≤ t)
    (t₂ : rate r₂ g₂ ≤ t) : rate (r₁ + r₂) (g₁ + g₂) ≤ t := by
  unfold rate at *
  rw [div_le_iff₀ h₁] at t₁
  rw [div_le_iff₀ h₂] at t₂
  rw [div_le_iff₀ (by linarith)]
  linarith

end Recycling

end Englib
