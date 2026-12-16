/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validity

/-!
# Containment building: definitions

The definitions of `Englib.Resources.Nuclear.Containment` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- A containment filled with air. Consistent units, kelvin. -/
structure Containment where
  /-- Free volume. -/
  volume : Rat
  /-- Initial pressure of the air. -/
  airPressure : Rat
  /-- Initial temperature. -/
  airTemp : Rat
  /-- Gas constant of steam, per unit of mass. -/
  steamConstant : Rat

namespace Containment

/-- Physically meaningful data. -/
def Sound (c : Containment) : Prop :=
  0 < c.volume ∧ 0 ≤ c.airPressure ∧ 0 < c.airTemp ∧ 0 ≤ c.steamConstant

instance decidableSound (c : Containment) : Decidable c.Sound := by unfold Sound; infer_instance

/-- Pressure with a mass `m` of steam at temperature `T`. -/
def pressure (c : Containment) (m T : Rat) : Rat :=
  c.airPressure * T / c.airTemp + m * c.steamConstant * T / c.volume

/-- Exact check: in the range of the tests, and within the design pressure. -/
def Check (c : Containment) (tests : List Validity.Point) (use : Validity.Point)
    (m T design : Rat) : Prop :=
  Validity.InHull tests use ∧ c.Sound ∧ c.pressure m T ≤ design

instance decidableCheck (c : Containment) (tests : List Validity.Point)
    (use : Validity.Point) (m T d : Rat) :
    Decidable (c.Check tests use m T d) := by
  unfold Check; infer_instance

end Containment

/-- Gas left after `n` days, losing a fraction `r` of what is left each day. -/
def remaining (M r : Rat) (n : Nat) : Rat := M * (1 - r) ^ n

end Nuclear

end Englib
