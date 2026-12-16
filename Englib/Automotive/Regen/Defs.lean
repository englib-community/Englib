/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Regenerative braking: definitions

The definitions of `Englib.Automotive.Regen` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400205`
-/

@[expose] public section

namespace Englib

namespace Regen

/-- Energy returned (J): efficiency `η`, mass `m` (kg), speeds `v₁ ≥ v₂` (m/s).
Over `Rat`, the model's `recovered` (`recoveredQ_eq`). -/
def recoveredQ (η m v₁ v₂ : Rat) : Rat := η * (m * (v₁ ^ 2 - v₂ ^ 2) / 2)

end Regen

end Englib
