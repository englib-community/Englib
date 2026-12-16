/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Sterilization: definitions

The definitions of `Englib.IndustrialBiotech.Sterilization` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `310699`
-/

@[expose] public section

namespace Englib

namespace Sterilization

/-- Survivors after `n` decimal reductions: `N₀ / 10ⁿ`.
Over `Rat`, the model's `survivors` (`survivorsQ_eq`). -/
def survivorsQ (N₀ : Rat) (n : Nat) : Rat := N₀ / 10 ^ n

end Sterilization

end Englib
