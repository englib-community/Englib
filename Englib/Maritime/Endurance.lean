/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Maritime.Endurance.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Range on the fuel carried

A ship with the fuel `F` burning `c` per hour at the speed `v` goes the distance `v F / c`. A
lower consumption at the same speed never shortens it.

## Main definitions

* `Endurance.range`.

## Main statements

* `Endurance.range_anti`: **burning less goes farther**.

## Implementation notes

Constant speed and consumption; weather, fouling and a reserve shorten the real range.

## Tags

endurance, range, fuel consumption, voyage planning

## Summary

- Contents: distance on the fuel carried
- Results: **burning less goes farther**

## Field

ANZSRC 2020 `401501`
-/

@[expose] public section

namespace Englib

namespace Endurance

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Range (nmi): speed `v` (kn), fuel `F` (t), consumption `c` (t/h). -/
def range (v F c : K) : K := v * F / c

/-- The checker's `rangeQ` (over `ℚ`, in `Defs`) is `range`. -/
theorem rangeQ_eq (v F c : ℚ) :
    rangeQ v F c = range v F c := rfl

/-- **Burning less goes farther.** -/
theorem range_anti {v F c c' : K} (hvF : 0 ≤ v * F) (hc : 0 < c) (h : c ≤ c') :
    range v F c' ≤ range v F c :=
  div_le_div_of_nonneg_left hvF hc h

end Endurance

end Englib
