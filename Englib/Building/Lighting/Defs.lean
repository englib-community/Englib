/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Lighting design (lumen method): definitions

The definitions of `Englib.Building.Lighting` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330201`
-/

@[expose] public section

namespace Englib

namespace Lighting

/-- Mean illuminance (lux) of `N` luminaires. -/
def illuminance (N : Nat) (Φ U M A : Rat) : Rat := N * Φ * U * M / A

/-- Number of luminaires, `⌈E A / (Φ U M)⌉`, as core Lean computes it. Over `Rat`, the model's
`count` (`countQ_eq`); written by hand. -/
def countQ (E A Φ U M : Rat) : Nat := (-(-(E * A / (Φ * U * M))).floor).toNat

end Lighting

end Englib

