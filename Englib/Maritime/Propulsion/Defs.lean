/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Engine power for a ship: definitions

The definitions of `Englib.Maritime.Propulsion` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401501`
-/

@[expose] public section

namespace Englib

namespace Propulsion

/-- Effective power (W): resistance `R` (N), speed `v` (m/s).
Over `Rat`, the model's `effective` (`effectiveQ_eq`). -/
def effectiveQ (R v : Rat) : Rat := R * v

/-- Brake power (W) with hull `ηH`, open-water `ηO`, relative rotative `ηR`, shaft `ηS`
efficiencies. Over `Rat`, the model's `brake` (`brakeQ_eq`). -/
def brakeQ (R v ηH ηO ηR ηS : Rat) : Rat := effectiveQ R v / (ηH * ηO * ηR * ηS)

/-- Cube law: power at speed `v`. Over `Rat`, the model's `cube` (`cubeQ_eq`). -/
def cubeQ (c v : Rat) : Rat := c * v ^ 3

end Propulsion

end Englib
