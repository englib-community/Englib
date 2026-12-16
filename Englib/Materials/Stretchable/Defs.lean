/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Stretchable conductors: definitions

The definitions of `Englib.Materials.Stretchable` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401611`
-/

@[expose] public section

namespace Englib

namespace Stretchable

/-- Resistance when stretched `s` times. Over `Rat`, the model's `resistance` (`resistanceQ_eq`). -/
def resistanceQ (R₀ s : Rat) : Rat := R₀ * s ^ 2

end Stretchable

end Englib
