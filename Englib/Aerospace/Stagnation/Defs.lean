/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Heating of very fast flight: definitions

The definitions of `Englib.Aerospace.Stagnation` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400106`
-/

@[expose] public section

namespace Englib

namespace Stagnation

/-- Stagnation temperature (Rat): air temperature `T` (Rat), ratio of heat capacities `γ`, Mach `M`.
Over `Rat`, the model's `temp` (`tempQ_eq`). -/
def tempQ (T γ M : Rat) : Rat := T * (1 + (γ - 1) * M ^ 2 / 2)

end Stagnation

end Englib
