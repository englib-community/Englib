/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Automotive.CrashPulse.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Crash pulse

A vehicle stopping from the speed `v` over the crush distance `s` decelerates on average by
`v² / (2 s)`. More crush distance, a gentler pulse for the occupants.

## Main definitions

* `CrashPulse.deceleration`.

## Main statements

* `CrashPulse.deceleration_anti`: **more crush, a gentler pulse**.

## Implementation notes

An average over the crush: peaks are higher, and the occupant's own deceleration depends on the
restraints.

## Tags

crash pulse, crush distance, deceleration, crashworthiness

## Summary

- Contents: mean deceleration over a crush distance
- Results: **more crush, a gentler pulse**

## Field

ANZSRC 2020 `400204`
-/

@[expose] public section

namespace Englib

namespace CrashPulse

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Mean deceleration (m/s²): speed `v` (m/s), crush distance `s` (m). -/
def deceleration (v s : K) : K := v ^ 2 / (2 * s)

/-- The checker's `decelerationQ` (over `ℚ`, in `Defs`) is `deceleration`. -/
theorem decelerationQ_eq (v s : ℚ) :
    decelerationQ v s = deceleration v s := rfl

/-- **More crush, a gentler pulse.** -/
theorem deceleration_anti {v s s' : K} (hs : 0 < s) (h : s ≤ s') :
    deceleration v s' ≤ deceleration v s :=
  div_le_div_of_nonneg_left (sq_nonneg v) (by linarith) (by linarith)

end CrashPulse

end Englib
