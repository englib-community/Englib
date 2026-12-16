/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Slow steaming: definitions

The definitions of `Englib.Maritime.SlowSteaming` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401501`
-/

@[expose] public section

namespace Englib

namespace SlowSteaming

/-- Fuel per hour `k V³` at speed `V` (`k` fitted to the ship).
Over `Rat`, the model's `rate` (`rateQ_eq`). -/
def rateQ (k V : Rat) : Rat := k * V ^ 3

/-- Fuel for a voyage of length `d` at speed `V`: `rate k V × d / V`.
Over `Rat`, the model's `trip` (`tripQ_eq`). -/
def tripQ (k V d : Rat) : Rat := rateQ k V * (d / V)

end SlowSteaming

end Englib
