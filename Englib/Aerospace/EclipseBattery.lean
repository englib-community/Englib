/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Aerospace.EclipseBattery.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Eclipse battery sizing

A spacecraft in eclipse draws the power `P` from its battery for the time `t`. A battery of
energy `C`, discharged at most to the depth `d` with the discharge efficiency `η`, carries the load
exactly when `P t ≤ d η C`, that is when `C` is at least `P t / (d η)`.

## Main definitions

* `EclipseBattery.needed`.

## Main statements

* `EclipseBattery.covers_iff`: **the battery carries the load exactly when it holds the energy
  needed**.

## Implementation notes

One eclipse, constant load; ageing reduces the capacity and the depth allowed comes from the
battery's cycle-life data.

## Tags

spacecraft, eclipse, battery, depth of discharge

## Summary

- Contents: battery energy for an eclipse
- Results: **the battery carries the load exactly when it holds the energy needed**

## Field

ANZSRC 2020 `400107`
-/

@[expose] public section

namespace Englib

namespace EclipseBattery

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Energy (Wh) the battery must hold: power `P` (W), eclipse `t` (h), depth of discharge `d`,
discharge efficiency `η`. -/
def needed (P t d η : K) : K := P * t / (d * η)

/-- The checker's `neededQ` (over `ℚ`, in `Defs`) is `needed`. -/
theorem neededQ_eq (P t d η : ℚ) :
    neededQ P t d η = needed P t d η := rfl

/-- **The battery carries the load exactly when it holds the energy needed.** -/
theorem covers_iff {P t d η C : K} (hd : 0 < d) (hη : 0 < η) :
    needed P t d η ≤ C ↔ P * t ≤ d * η * C := by
  unfold needed
  rw [div_le_iff₀ (mul_pos hd hη), mul_comm C]

end EclipseBattery

end Englib
