/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Lift and stall speed: definitions

The definitions of `Englib.Aerospace.StallSpeed` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400103`
-/

@[expose] public section

namespace Englib

namespace StallSpeed

/-- Lift `½ ρ V² S C_L` (N). Over `Rat`, the model's `lift` (`liftQ_eq`). -/
def liftQ (ρ V S CL : Rat) : Rat := ρ * V ^ 2 * S * CL / 2

/-- Square of the stall speed `2 W / (ρ S C_L)` (m²/s²).
Over `Rat`, the model's `stallSq` (`stallSqQ_eq`). -/
def stallSqQ (W ρ S CL : Rat) : Rat := 2 * W / (ρ * S * CL)

end StallSpeed

end Englib
