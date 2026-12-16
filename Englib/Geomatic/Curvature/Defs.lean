/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Curvature and refraction in levelling: definitions

The definitions of `Englib.Geomatic.Curvature` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401306`
-/

@[expose] public section

namespace Englib

namespace Curvature

/-- Correction (m): refraction coefficient `k`, distance `d` (m), Earth radius `R` (m).
Over `Rat`, the model's `correction` (`correctionQ_eq`). -/
def correctionQ (k d R : Rat) : Rat := (1 - k) * d ^ 2 / (2 * R)

end Curvature

end Englib
