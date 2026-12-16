/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Radio links: definitions

The definitions of `Englib.Communications.Radio` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400608`
-/

@[expose] public section

namespace Englib

namespace Radio

/-- Power received at the distance `d`: `g` groups power sent, antennas and wavelength
(`P G G' (λ / 4π)²`). Over `Rat`, the model's `received` (`receivedQ_eq`). -/
def receivedQ (g d : Rat) : Rat := g / d ^ 2

end Radio

end Englib
