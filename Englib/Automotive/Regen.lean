/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Automotive.Regen.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Regenerative braking

Slowing a vehicle of mass `m` from `v₁` to `v₂` releases the kinetic energy
`m (v₁² − v₂²) / 2`; regenerative braking with the round efficiency `η` returns `η` of it to the
battery, never more than was released.

## Main definitions

* `Regen.recovered`.

## Main statements

* `Regen.recovered_le`: **never more than the kinetic energy released**.

## Implementation notes

Friction brakes, rolling and air drag take part of the energy before it reaches the motor; the
efficiency given must cover the whole path to the battery.

## Tags

regenerative braking, kinetic energy, electric vehicle

## Summary

- Contents: energy returned by regenerative braking
- Results: **never more than the kinetic energy released**

## Field

ANZSRC 2020 `400205`
-/

@[expose] public section

namespace Englib

namespace Regen

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Energy returned (J): efficiency `η`, mass `m` (kg), speeds `v₁ ≥ v₂` (m/s). -/
def recovered (η m v₁ v₂ : K) : K := η * (m * (v₁ ^ 2 - v₂ ^ 2) / 2)

/-- The checker's `recoveredQ` (over `ℚ`, in `Defs`) is `recovered`. -/
theorem recoveredQ_eq (η m v₁ v₂ : ℚ) :
    recoveredQ η m v₁ v₂ = recovered η m v₁ v₂ := rfl

/-- **Never more than the kinetic energy released.** -/
theorem recovered_le {η m v₁ v₂ : K} (hη : η ≤ 1) (hE : 0 ≤ m * (v₁ ^ 2 - v₂ ^ 2) / 2) :
    recovered η m v₁ v₂ ≤ m * (v₁ ^ 2 - v₂ ^ 2) / 2 := by
  unfold recovered
  nlinarith

end Regen

end Englib
