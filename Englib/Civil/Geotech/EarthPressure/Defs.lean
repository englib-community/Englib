/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Soil: slopes, earth pressure, retaining walls: definitions

The definitions of `Englib.Civil.Geotech.EarthPressure` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400502`
-/

@[expose] public section

namespace Englib

namespace Geotech

/-- A retaining wall, for one unit of length. -/
structure Wall where
  /-- Largest pressure coefficient. -/
  k : Rat
  /-- Weight of the soil per unit volume. -/
  soil : Rat
  /-- Height. -/
  height : Rat
  /-- Weight of the wall. -/
  weight : Rat
  /-- Distance from the toe to the line of the weight. -/
  arm : Rat
  /-- Friction coefficient under the base. -/
  friction : Rat
  /-- Required safety factor, chosen by the user. -/
  factor : Rat

namespace Wall

variable (w : Wall)

/-- Thrust of the soil. -/
def thrust : Rat := w.k * w.soil * w.height ^ 2 / 2

/-- **Exact check** against sliding and overturning. -/
def Check : Prop :=
  (0 ≤ w.soil ∧ 0 ≤ w.height ∧ 1 ≤ w.factor) ∧
    w.factor * w.thrust ≤ w.friction * w.weight ∧
    w.factor * (w.thrust * (w.height / 3)) ≤ w.weight * w.arm

instance decidableCheck : Decidable w.Check := by unfold Check; infer_instance

variable {w}

end Wall

end Geotech

end Englib
