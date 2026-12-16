/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Distance to the horizon: definitions

The definitions of `Englib.Geomatic.Horizon` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401303`
-/

@[expose] public section

namespace Englib

namespace Horizon

/-- Square of the distance to the horizon (m²): radius `R` (m), height `h` (m).
Over `Rat`, the model's `reachSq` (`reachSqQ_eq`). -/
def reachSqQ (R h : Rat) : Rat := 2 * R * h + h ^ 2

end Horizon

end Englib
