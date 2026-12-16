/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Rainwater harvesting: definitions

The definitions of `Englib.Building.RainHarvest` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330206`
-/

@[expose] public section

namespace Englib

namespace RainHarvest

/-- Water collected (m³): runoff coefficient `c`, plan area `A` (m²), rainfall `R` (m).
Over `Rat`, the model's `collected` (`collectedQ_eq`). -/
def collectedQ (c A R : Rat) : Rat := c * A * R

end RainHarvest

end Englib
