/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Divider.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Voltage dividers with tolerances

Two resistors `R₁` (top) and `R₂` (bottom) divide a voltage: `V R₂ / (R₁ + R₂)`. Real resistors
are only known within a tolerance.

## Main definitions

* `Divider.out`: output voltage.

## Main statements

* `Divider.out_bounds`: **with `R₁` in `[a₁, b₁]` and `R₂` in `[a₂, b₂]`, the output lies between
  `out V b₁ a₂` and `out V a₁ b₂`** (the worst cases).
* `Divider.out_le`: the output never exceeds the input.

## Implementation notes

No load on the output.

## Tags

voltage divider, tolerance, worst case

## Summary

- Contents: voltage dividers with resistor tolerances
- Results: **worst-case output bounds from the resistor tolerances**

## Field

ANZSRC 2020 `400999`
-/

@[expose] public section

namespace Englib

namespace Divider

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Output (V): input `V`, top resistor `R₁`, bottom resistor `R₂` (Ω). -/
def out (V R₁ R₂ : K) : K := V * R₂ / (R₁ + R₂)

/-- The checker's `outQ` (over `ℚ`, in `Defs`) is `out`. -/
theorem outQ_eq (V R₁ R₂ : ℚ) :
    outQ V R₁ R₂ = out V R₁ R₂ := rfl

/-- **Worst-case bounds.** -/
theorem out_bounds {V R₁ R₂ a₁ b₁ a₂ b₂ : K} (hV : 0 ≤ V) (ha₁ : 0 < a₁) (h₁ : a₁ ≤ R₁)
    (h₁' : R₁ ≤ b₁) (ha₂ : 0 < a₂) (h₂ : a₂ ≤ R₂) (h₂' : R₂ ≤ b₂) :
    out V b₁ a₂ ≤ out V R₁ R₂ ∧ out V R₁ R₂ ≤ out V a₁ b₂ := by
  unfold out
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul h₂ h₁' (by linarith) (by linarith)
    nlinarith [mul_nonneg hV (sub_nonneg.2 this)]
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul h₂' h₁ ha₁.le (by linarith)
    nlinarith [mul_nonneg hV (sub_nonneg.2 this)]

/-- The output never exceeds the input. -/
theorem out_le {V R₁ R₂ : K} (hV : 0 ≤ V) (h₁ : 0 ≤ R₁) (h₂ : 0 < R₂) : out V R₁ R₂ ≤ V := by
  unfold out
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Divider

end Englib
