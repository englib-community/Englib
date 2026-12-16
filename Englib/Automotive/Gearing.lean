/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Automotive.Gearing.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Gearing

The engine turns at `ω` (rad/s) with torque `T` (N·m). Through the overall gear ratio `G` and
wheels of radius `r` (m) the car moves at `ω r / G` and pushes with `T G η / r`, where `η` is the
driveline efficiency.

## Main definitions

* `Gearing.speed`: road speed `ω r / G` (m/s).
* `Gearing.force`: tractive force `T G η / r` (N).

## Main statements

* `Gearing.power`: **force × speed = `η T ω`**.
* `Gearing.force_mono`: a lower gear (larger `G`) pushes harder.

## Implementation notes

No wheel slip; `η` is one number for the whole driveline.

## Tags

gear ratio, tractive force, powertrain

## Summary

- Contents: gears, road speed and tractive force
- Results: **tractive force × road speed = efficiency × engine power, in every gear**

## Field

ANZSRC 2020 `400299`
-/

@[expose] public section

namespace Englib

namespace Gearing

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Road speed `ω r / G` (m/s). -/
def speed (ω r G : K) : K := ω * r / G

/-- The checker's `speedQ` (over `ℚ`, in `Defs`) is `speed`. -/
theorem speedQ_eq (ω r G : ℚ) :
    speedQ ω r G = speed ω r G := rfl

/-- Tractive force `T G η / r` (N). -/
def force (T G η r : K) : K := T * G * η / r

/-- The checker's `forceQ` (over `ℚ`, in `Defs`) is `force`. -/
theorem forceQ_eq (T G η r : ℚ) :
    forceQ T G η r = force T G η r := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Force × speed = `η T ω`, whatever the gear.** -/
theorem power {ω r G T η : K} (hr : r ≠ 0) (hG : G ≠ 0) :
    force T G η r * speed ω r G = η * (T * ω) := by
  unfold force speed
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hr hG)]
  ring

/-- A lower gear (larger ratio `G`) pushes harder. -/
theorem force_mono {T G G' η r : K} (hT : 0 ≤ T) (hη : 0 ≤ η) (hr : 0 < r) (h : G ≤ G') :
    force T G η r ≤ force T G' η r := by
  unfold force
  rw [div_le_div_iff_of_pos_right hr]
  have := mul_nonneg hT hη
  nlinarith

end Gearing

end Englib
