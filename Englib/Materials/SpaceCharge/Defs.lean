/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Space-charge-limited current (Mott–Gurney): definitions

The definitions of `Englib.Materials.SpaceCharge` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401608`
-/

@[expose] public section

namespace Englib

namespace SpaceCharge

/-- Current density (A/m²): permittivity `ε`, mobility `μ`, voltage `V`, thickness `L`.
Over `Rat`, the model's `current` (`currentQ_eq`). -/
def currentQ (ε μ V L : Rat) : Rat := 9 / 8 * ε * μ * V ^ 2 / L ^ 3

/-- Mobility from the measured current density `J`.
Over `Rat`, the model's `mobility` (`mobilityQ_eq`). -/
def mobilityQ (J ε V L : Rat) : Rat := 8 * J * L ^ 3 / (9 * ε * V ^ 2)

end SpaceCharge

end Englib
