/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Precision.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Measuring at the wrong temperature

A part and a scale both expand with heat. If they expand alike, the reading stays right.

## Main definitions

* `Precision.reading`: length read for a part of length `L` (at the reference temperature), with
  expansion coefficients `αp` (part) and `αs` (scale), at a temperature difference `Δ`.

## Main statements

* `Precision.reading_same`: **same coefficient, exact reading**.
* `Precision.reading_ge`: a part that expands more reads long when it is warm.

## Implementation notes

Linear expansion, uniform temperature.

## Tags

thermal expansion, metrology, precision engineering

## Summary

- Contents: measuring when it is warm
- Results: **a part and a scale of the same material read true at any temperature**

## Field

ANZSRC 2020 `401412`
-/

@[expose] public section

namespace Englib

namespace Precision

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Length read: the part grows by `1 + αp Δ`, the units of the scale by `1 + αs Δ`. -/
def reading (L αp αs Δ : K) : K := L * (1 + αp * Δ) / (1 + αs * Δ)

/-- The checker's `readingQ` (over `ℚ`, in `Defs`) is `reading`. -/
theorem readingQ_eq (L αp αs Δ : ℚ) :
    readingQ L αp αs Δ = reading L αp αs Δ := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Same coefficient, exact reading.** -/
theorem reading_same {L α Δ : K} (h : 1 + α * Δ ≠ 0) : reading L α α Δ = L := by
  unfold reading
  field_simp

/-- A part that expands more than the scale reads long when it is warm. -/
theorem reading_ge {L αp αs Δ : K} (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (hα : αs ≤ αp)
    (hs : 0 < 1 + αs * Δ) : L ≤ reading L αp αs Δ := by
  unfold reading
  rw [le_div_iff₀ hs]
  have : αs * Δ ≤ αp * Δ := mul_le_mul_of_nonneg_right hα hΔ
  nlinarith

end Precision

end Englib
