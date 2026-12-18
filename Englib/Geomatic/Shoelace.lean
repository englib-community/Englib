/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Geomatic.Shoelace.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Area of a parcel from its corners (shoelace formula)

A polygon with corners `(x i, y i)` in order has twice its signed area equal to
`∑ (x i y (i+1) - x (i+1) y i)`, the next corner after the last being the first.

## Main definitions

* `Shoelace.twiceArea`.

## Main statements

* `Shoelace.twiceArea_translate`: **moving the polygon does not change its area**.
* `Shoelace.twiceArea_scale`: scaling the map by `k` multiplies the area by `k²`.

## Implementation notes

Plane coordinates (a projection); the sign gives the direction of the corners.

## Tags

shoelace formula, polygon area, GIS, cadastre

## Summary

- Contents: area of a parcel from its corners (shoelace)
- Results: **moving the parcel does not change its area**

## Field

ANZSRC 2020 `401302`
-/

@[expose] public section

namespace Englib

namespace Shoelace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Twice the signed area of the polygon with corners `x`, `y`. -/
def twiceArea {n : ℕ} (x y : Fin n → K) : K :=
  ∑ i, (x i * y (finRotate n i) - x (finRotate n i) * y i)

/-- The checker's `nextQ` (in `Defs`, written by hand) is `finRotate`. -/
theorem nextQ_eq {n : ℕ} (i : Fin n) : nextQ i = finRotate n i := by
  have := i.neZero
  rw [finRotate_apply]
  ext
  simp [nextQ, Fin.val_add]

/-- The checker's `twiceAreaQ` (over `ℚ`, in `Defs`, written by hand) is `twiceArea`. -/
theorem twiceAreaQ_eq {n : ℕ} (x y : Fin n → ℚ) : twiceAreaQ x y = twiceArea x y := by
  simp only [twiceAreaQ, twiceArea, Fin.sum_ofFn, nextQ_eq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Moving the polygon does not change its area.** -/
theorem twiceArea_translate {n : ℕ} (x y : Fin n → K) (a b : K) :
    twiceArea (fun i => x i + a) (fun i => y i + b) = twiceArea x y := by
  unfold twiceArea
  have hx : ∑ i, x (finRotate n i) = ∑ i, x i := Equiv.sum_comp (finRotate n) x
  have hy : ∑ i, y (finRotate n i) = ∑ i, y i := Equiv.sum_comp (finRotate n) y
  have e : ∀ i, (x i + a) * (y (finRotate n i) + b) - (x (finRotate n i) + a) * (y i + b) =
      (x i * y (finRotate n i) - x (finRotate n i) * y i) + (a * y (finRotate n i) - a * y i) +
        (b * x i - b * x (finRotate n i)) := fun i => by ring
  rw [sum_congr rfl fun i _ => e i]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hx, hy]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Scaling the map by `k` multiplies the area by `k²`. -/
theorem twiceArea_scale {n : ℕ} (x y : Fin n → K) (k : K) :
    twiceArea (fun i => k * x i) (fun i => k * y i) = k ^ 2 * twiceArea x y := by
  unfold twiceArea
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

end Shoelace

end Englib
