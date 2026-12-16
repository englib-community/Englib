/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Choosing a light material: definitions

The definitions of `Englib.Automotive.Lightweight` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400202`
-/

@[expose] public section

namespace Englib

namespace Lightweight

/-- Mass (kg) of a tie of stiffness `k` (N/m) and length `L` (m), made of a material of density `ρ`
(kg/m³) and modulus `E` (Pa). Over `Rat`, the model's `tieMass` (`tieMassQ_eq`). -/
def tieMassQ (ρ E k L : Rat) : Rat := ρ * k * L ^ 2 / E

end Lightweight

end Englib
