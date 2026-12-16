/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Molecules as messengers: definitions

The definitions of `Englib.Communications.Diffusion` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400603`
-/

@[expose] public section

namespace Englib

namespace Diffusion

/-- Typical time (s) to travel `x` (m) with a diffusivity `D` (m²/s).
Over `Rat`, the model's `time` (`timeQ_eq`). -/
def timeQ (x D : Rat) : Rat := x ^ 2 / (2 * D)

end Diffusion

end Englib
