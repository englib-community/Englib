/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Sliding on a chute: definitions

The definitions of `Englib.OtherEngineering.Chute` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409903`
-/

@[expose] public section

namespace Englib

namespace Chute

/-- Acceleration down the chute (m/s²): gravity `g`, sine `s`, cosine `c`, friction `μ`.
Over `Rat`, the model's `accel` (`accelQ_eq`). -/
def accelQ (g s c μ : Rat) : Rat := g * (s - μ * c)

end Chute

end Englib
