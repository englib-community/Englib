/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Geomatic.Horizon.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Distance to the horizon

From the height `h` above a sphere of radius `R`, the line of sight touches the surface at the
distance `d` with `d² = 2 R h + h²`; a point at the distance `d` is visible exactly when
`d² ≤ 2 R h + h²`. A higher eye sees farther.

## Main definitions

* `Horizon.reachSq`.

## Main statements

* `Horizon.reachSq_mono`: **a higher eye sees farther**.

## Implementation notes

Geometric horizon on a sphere: refraction lengthens it, terrain and the target's own height
change it.

## Tags

horizon, line of sight, radar, navigation

## Summary

- Contents: how far the horizon is
- Results: **a higher eye sees farther**

## Field

ANZSRC 2020 `401303`
-/

@[expose] public section

namespace Englib

namespace Horizon

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Square of the distance to the horizon (m²): radius `R` (m), height `h` (m). -/
def reachSq (R h : K) : K := 2 * R * h + h ^ 2

/-- The checker's `reachSqQ` (over `ℚ`, in `Defs`) is `reachSq`. -/
theorem reachSqQ_eq (R h : ℚ) :
    reachSqQ R h = reachSq R h := rfl

/-- **A higher eye sees farther.** -/
theorem reachSq_mono {R h h' : K} (hR : 0 ≤ R) (hh : 0 ≤ h) (h1 : h ≤ h') :
    reachSq R h ≤ reachSq R h' := by
  unfold reachSq
  nlinarith

end Horizon

end Englib
