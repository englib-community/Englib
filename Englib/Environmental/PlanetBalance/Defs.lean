/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Temperature of a planet (energy balance): definitions

The definitions of `Englib.Environmental.PlanetBalance` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401103`
-/

@[expose] public section

namespace Englib

namespace PlanetBalance

/-- Balance: sunlight `S` (W/m²), albedo `a`, emissivity `ε`, constant `σ`, temperature `T` (Rat).
Over `Rat`, the model's `Balanced` (`BalancedQ_eq`). -/
def BalancedQ (S a ε σ T : Rat) : Prop := S * (1 - a) / 4 = ε * σ * T ^ 4

end PlanetBalance

end Englib
