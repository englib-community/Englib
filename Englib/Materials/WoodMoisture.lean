/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Materials.WoodMoisture.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wood that shrinks as it dries

Wood shrinks only when its moisture falls below the fibre saturation point `f` (about 30 %), and
then about in proportion.

## Main definitions

* `WoodMoisture.moisture`: moisture content on a dry basis.
* `WoodMoisture.shrink`: change of a size `D` when the moisture goes from `m` to `m'`.

## Main statements

* `WoodMoisture.shrink_above`: **no shrinkage above the fibre saturation point**.
* `WoodMoisture.shrink_nonneg`: drying never makes the wood grow.

## Implementation notes

`s` is the total shrinkage from green to oven-dry for the direction considered (tangential, radial),
from tables for the species.

## Tags

timber, moisture content, shrinkage, fibre saturation point

## Summary

- Contents: wood that shrinks as it dries
- Results: **no shrinkage above the fibre saturation point**; drying never makes it grow

## Field

ANZSRC 2020 `401610`
-/

@[expose] public section

namespace Englib

namespace WoodMoisture

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Moisture content: wet and dry masses. -/
def moisture (wet dry : K) : K := (wet - dry) / dry

/-- The checker's `moistureQ` (over `ℚ`, in `Defs`) is `moisture`. -/
theorem moistureQ_eq (wet dry : ℚ) :
    moistureQ wet dry = moisture wet dry := rfl

/-- Shrinkage of a size `D` from moisture `m` to `m'`: total shrinkage `s`, fibre saturation `f`. -/
def shrink (D s f m m' : K) : K := D * s * (min m f - min m' f) / f

/-- The checker's `shrinkQ` (over `ℚ`, in `Defs`) is `shrink`. -/
theorem shrinkQ_eq (D s f m m' : ℚ) :
    shrinkQ D s f m m' = shrink D s f m m' := rfl

omit [IsStrictOrderedRing K] in
/-- **No shrinkage above the fibre saturation point.** -/
theorem shrink_above {D s f m m' : K} (hm : f ≤ m) (hm' : f ≤ m') : shrink D s f m m' = 0 := by
  unfold shrink
  rw [min_eq_right hm, min_eq_right hm']
  simp

/-- Drying never makes the wood grow. -/
theorem shrink_nonneg {D s f m m' : K} (hD : 0 ≤ D) (hs : 0 ≤ s) (hf : 0 < f) (h : m' ≤ m) :
    0 ≤ shrink D s f m m' := by
  unfold shrink
  have : min m' f ≤ min m f := min_le_min_right f h
  apply div_nonneg _ hf.le
  exact mul_nonneg (mul_nonneg hD hs) (by linarith)

end WoodMoisture

end Englib
