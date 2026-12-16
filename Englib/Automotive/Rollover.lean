/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Automotive.Rollover.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Static rollover threshold

A rigid vehicle with the track width `t` and the height of its centre of mass `h` starts to lift
its inner wheels in a steady turn when the lateral acceleration reaches `g t / (2 h)`: the moment of
the lateral force `m a h` then equals the restoring moment of the weight `m g t / 2`. A wider track
or a lower centre of mass raises the threshold.

## Main definitions

* `Rollover.threshold`.

## Main statements

* `Rollover.no_lift`: **below the threshold the weight's moment holds the vehicle**.
* `Rollover.threshold_mono`: **a wider track, a higher threshold**.

## Implementation notes

Rigid body on a flat road; suspension roll and tyre deflection lower the real threshold, and
tripped rollovers (kerbs, soft ground) are another matter.

## Tags

rollover, static stability factor, track width, centre of mass

## Summary

- Contents: lateral acceleration at which a vehicle starts to tip
- Results: **a wider track, a higher threshold**

## Field

ANZSRC 2020 `400204`
-/

@[expose] public section

namespace Englib

namespace Rollover

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Lateral acceleration (m/s²) at which the inner wheels lift: gravity `g`, track `t` (m), height
of the centre of mass `h` (m). -/
def threshold (g t h : K) : K := g * t / (2 * h)

/-- The checker's `thresholdQ` (over `ℚ`, in `Defs`) is `threshold`. -/
theorem thresholdQ_eq (g t h : ℚ) :
    thresholdQ g t h = threshold g t h := rfl

/-- **Below the threshold the weight's moment holds the vehicle**: `a h ≤ g t / 2`. -/
theorem no_lift {g t h a : K} (hh : 0 < h) (ha : a ≤ threshold g t h) : a * h ≤ g * t / 2 := by
  unfold threshold at ha
  rw [le_div_iff₀ (by linarith)] at ha
  linarith

/-- **A wider track, a higher threshold.** -/
theorem threshold_mono {g t t' h : K} (hg : 0 ≤ g) (hh : 0 < h) (ht : t ≤ t') :
    threshold g t h ≤ threshold g t' h :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hg) (by linarith)

end Rollover

end Englib
