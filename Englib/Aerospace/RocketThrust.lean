/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Aerospace.RocketThrust.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rocket thrust

A rocket engine with the mass flow `ṁ`, the exhaust speed `vₑ`, the exit pressure `pₑ` and the
exit area `Aₑ` gives the thrust `ṁ vₑ + (pₑ − pₐ) Aₑ` at the ambient pressure `pₐ`: momentum plus
pressure thrust. The same engine gives more thrust higher up.

## Main definitions

* `RocketThrust.thrust`.

## Main statements

* `RocketThrust.thrust_anti`: **lower ambient pressure, more thrust**.
* `RocketThrust.thrust_vacuum`: in vacuum the thrust is `ṁ vₑ + pₑ Aₑ`.

## Implementation notes

One-dimensional exhaust at the exit plane; flow separation in an overexpanded nozzle at sea
level breaks the model.

## Tags

rocket, thrust, nozzle, ambient pressure

## Summary

- Contents: thrust of a rocket engine
- Results: **lower ambient pressure, more thrust**

## Field

ANZSRC 2020 `400107`
-/

@[expose] public section

namespace Englib

namespace RocketThrust

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Thrust (N): mass flow `m` (kg/s), exhaust speed `ve` (m/s), exit pressure `pe` (Pa), ambient
pressure `pa` (Pa), exit area `Ae` (m²). -/
def thrust (m ve pe pa Ae : K) : K := m * ve + (pe - pa) * Ae

/-- The checker's `thrustQ` (over `ℚ`, in `Defs`) is `thrust`. -/
theorem thrustQ_eq (m ve pe pa Ae : ℚ) :
    thrustQ m ve pe pa Ae = thrust m ve pe pa Ae := rfl

/-- **Lower ambient pressure, more thrust.** -/
theorem thrust_anti {m ve pe pa pa' Ae : K} (hA : 0 ≤ Ae) (h : pa' ≤ pa) :
    thrust m ve pe pa Ae ≤ thrust m ve pe pa' Ae := by
  unfold thrust
  nlinarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- In vacuum the thrust is `ṁ vₑ + pₑ Aₑ`. -/
theorem thrust_vacuum (m ve pe Ae : K) : thrust m ve pe 0 Ae = m * ve + pe * Ae := by
  unfold thrust
  ring

end RocketThrust

end Englib
