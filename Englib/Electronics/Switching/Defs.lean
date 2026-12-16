/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Power of digital chips: definitions

The definitions of `Englib.Electronics.Switching` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400908`
-/

@[expose] public section

namespace Englib

namespace Switching

/-- Dynamic power (W): activity `a`, capacitance `C` (F), supply `V` (V), clock `f` (Hz).
Over `Rat`, the model's `power` (`powerQ_eq`). -/
def powerQ (a C V f : Rat) : Rat := a * C * V ^ 2 * f

/-- Energy per clock cycle (J). Over `Rat`, the model's `energyPerCycle` (`energyPerCycleQ_eq`). -/
def energyPerCycleQ (a C V : Rat) : Rat := a * C * V ^ 2

end Switching

end Englib
