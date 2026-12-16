/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Geomatic.Curvature.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Curvature and refraction in levelling

A level line of sight over the distance `d` drops away from the curved Earth of radius `R`; bent
back by refraction with the coefficient `k`, the staff reading is too high by
`(1 − k) d² / (2 R)`. The correction grows with the distance.

## Main definitions

* `Curvature.correction`.

## Main statements

* `Curvature.correction_mono`: **a longer sight, a larger correction**.

## Implementation notes

The spherical Earth and the small-angle form; the refraction coefficient changes with the
weather near the ground and is an input.

## Tags

levelling, curvature, refraction, sight length

## Summary

- Contents: curvature and refraction correction of a sight
- Results: **a longer sight, a larger correction**

## Field

ANZSRC 2020 `401306`
-/

@[expose] public section

namespace Englib

namespace Curvature

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Correction (m): refraction coefficient `k`, distance `d` (m), Earth radius `R` (m). -/
def correction (k d R : K) : K := (1 - k) * d ^ 2 / (2 * R)

/-- The checker's `correctionQ` (over `ℚ`, in `Defs`) is `correction`. -/
theorem correctionQ_eq (k d R : ℚ) :
    correctionQ k d R = correction k d R := rfl

/-- **A longer sight, a larger correction.** -/
theorem correction_mono {k d d' R : K} (hk : k ≤ 1) (hR : 0 < R) (hd : 0 ≤ d) (h : d ≤ d') :
    correction k d R ≤ correction k d' R := by
  unfold correction
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  nlinarith

end Curvature

end Englib
