/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Automotive.Grade.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Climbing a grade

To climb a grade `s` (rise over run) a vehicle of mass `m` must push with `m g (f + s)`, where `f`
is the rolling coefficient. For small grades the sine of the angle is close to `s`.

## Main definitions

* `Grade.force`: `m g (f + s)` (N).

## Main statements

* `Grade.climbs_iff`: **force `F` is enough exactly when `s ≤ F / (m g) − f`**.
* `Grade.force_mono`: a steeper grade needs more force.

## Implementation notes

Small-angle approximation (sine ≈ tangent); at constant low speed, so no air drag.

## Tags

grade, gradeability, traction

## Summary

- Contents: climbing a grade
- Results: **a vehicle climbs a grade `s` exactly when `s ≤ F / (m g) − f`**

## Field

ANZSRC 2020 `400299`
-/

@[expose] public section

namespace Englib

namespace Grade

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Force to climb the grade `s`: `m g (f + s)` (N). -/
def force (m g f s : K) : K := m * g * (f + s)

/-- The checker's `forceQ` (over `ℚ`, in `Defs`) is `force`. -/
theorem forceQ_eq (m g f s : ℚ) :
    forceQ m g f s = force m g f s := rfl

/-- **A force `F` is enough exactly when `s ≤ F / (m g) − f`.** -/
theorem climbs_iff {m g f s F : K} (hmg : 0 < m * g) :
    force m g f s ≤ F ↔ s ≤ F / (m * g) - f := by
  unfold force
  rw [le_sub_iff_add_le, le_div_iff₀ hmg]
  constructor <;> intro h <;> linarith

/-- A steeper grade needs more force. -/
theorem force_mono {m g f s s' : K} (hmg : 0 ≤ m * g) (h : s ≤ s') :
    force m g f s ≤ force m g f s' :=
  mul_le_mul_of_nonneg_left (by linarith) hmg

end Grade

end Englib
