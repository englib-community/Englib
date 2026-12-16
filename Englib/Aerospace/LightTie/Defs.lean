/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# The lightest tie: definitions

The definitions of `Englib.Aerospace.LightTie` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400101`
-/

@[expose] public section

namespace Englib

namespace LightTie

/-- Mass (kg) of a tie: density `ρ` (kg/m³), allowed stress `σ` (Pa), length `L` (m), force
`F` (N). Over `Rat`, the model's `mass` (`massQ_eq`). -/
def massQ (ρ σ L F : Rat) : Rat := ρ * L * F / σ

end LightTie

end Englib
