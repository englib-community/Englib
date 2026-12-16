/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.OtherEngineering.FieldCapacity.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Field capacity of a farm machine

A machine of working width `w` moving at the speed `v` with the field efficiency `e` covers
`w v e` per hour. A faster pass never covers less.

## Main definitions

* `FieldCapacity.rate`.

## Main statements

* `FieldCapacity.rate_mono`: **faster, more area**.

## Implementation notes

The field efficiency covers turns, overlaps and filling; it is measured or taken from the
method used for this machine and field.

## Tags

field capacity, farm machinery, working width, field efficiency

## Summary

- Contents: area a machine covers per hour
- Results: **faster, more area**

## Field

ANZSRC 2020 `409901`
-/

@[expose] public section

namespace Englib

namespace FieldCapacity

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Area rate (m²/h): width `w` (m), speed `v` (m/h), efficiency `e`. -/
def rate (w v e : K) : K := w * v * e

/-- The checker's `rateQ` (over `ℚ`, in `Defs`) is `rate`. -/
theorem rateQ_eq (w v e : ℚ) :
    rateQ w v e = rate w v e := rfl

/-- **Faster, more area.** -/
theorem rate_mono {w v v' e : K} (hw : 0 ≤ w) (he : 0 ≤ e) (h : v ≤ v') :
    rate w v e ≤ rate w v' e :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) he

end FieldCapacity

end Englib
