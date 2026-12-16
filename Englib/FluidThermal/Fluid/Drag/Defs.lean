/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Air resistance: definitions

The definitions of `Englib.FluidThermal.Fluid.Drag` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401201`
-/

@[expose] public section

namespace Englib

namespace Drag

/-- Drag (N): air density `ρ` (kg/m³), coefficient `Cd`, frontal area `A` (m²), speed `v` (m/s).
Over `Rat`, the model's `force` (`forceQ_eq`). -/
def forceQ (ρ Cd A v : Rat) : Rat := ρ * Cd * A * v ^ 2 / 2

/-- Power (W) to push through the air. Over `Rat`, the model's `power` (`powerQ_eq`). -/
def powerQ (ρ Cd A v : Rat) : Rat := forceQ ρ Cd A v * v

/-- Square of the terminal speed of a mass `m` under gravity `g`.
Over `Rat`, the model's `terminalSq` (`terminalSqQ_eq`). -/
def terminalSqQ (m g ρ Cd A : Rat) : Rat := 2 * m * g / (ρ * Cd * A)

end Drag

end Englib
