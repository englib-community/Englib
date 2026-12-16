/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Crew size and duration: definitions

The definitions of `Englib.Building.Crew` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330205`
-/

@[expose] public section

namespace Englib

namespace Crew

/-- Duration (days). Over `Rat`, the model's `duration` (`durationQ_eq`). -/
def durationQ (Q n p : Rat) : Rat := Q / (n * p)

end Crew

end Englib
