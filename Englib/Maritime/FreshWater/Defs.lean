/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Draught and water density: definitions

The definitions of `Englib.Maritime.FreshWater` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401599`
-/

@[expose] public section

namespace Englib

namespace FreshWater

/-- Draught in the water of density `ρ'`. Over `Rat`, the model's `draught` (`draughtQ_eq`). -/
def draughtQ (T ρ ρ' : Rat) : Rat := T * ρ / ρ'

end FreshWater

end Englib
