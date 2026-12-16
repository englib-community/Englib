/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Resonant mass sensors: definitions

The definitions of `Englib.Nanotechnology.MassSensor` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401801`
-/

@[expose] public section

namespace Englib

namespace MassSensor

/-- Square of the angular frequency. Over `Rat`, the model's `omegaSq` (`omegaSqQ_eq`). -/
def omegaSqQ (k m : Rat) : Rat := k / m

/-- Added mass from the squared frequencies after (`ω²`) and before (`ω₀²`).
Over `Rat`, the model's `added` (`addedQ_eq`). -/
def addedQ (k w w₀ : Rat) : Rat := k / w - k / w₀

end MassSensor

end Englib
