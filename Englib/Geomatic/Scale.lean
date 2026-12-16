/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Geomatic.Scale.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Map scale

On a map at scale 1 : `S`, a length `a` on the map is `S a` on the ground.

## Main definitions

* `Scale.ground`: `S a`.

## Main statements

* `Scale.area_scale`: **areas grow by `S²`**.
* `Scale.ground_map`: from ground to map and back.

## Implementation notes

A flat map of a small area; projections change the scale across a large map.

## Tags

cartography, map scale

## Summary

- Contents: map scale
- Results: **at scale 1 : `S`, lengths grow by `S` and areas by `S²`**

## Field

ANZSRC 2020 `401301`
-/

@[expose] public section

namespace Englib

namespace Scale

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Ground length `S a` of the map length `a`. -/
def ground (S a : K) : K := S * a

/-- The checker's `groundQ` (over `ℚ`, in `Defs`) is `ground`. -/
theorem groundQ_eq (S a : ℚ) :
    groundQ S a = ground S a := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Areas grow by `S²`.** -/
theorem area_scale (S a b : K) : ground S a * ground S b = S ^ 2 * (a * b) := by
  unfold ground
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The ground length `g` is drawn as `g / S`. -/
theorem ground_map {S : K} (hS : S ≠ 0) (g : K) : ground S (g / S) = g := by
  unfold ground
  field_simp

end Scale

end Englib
