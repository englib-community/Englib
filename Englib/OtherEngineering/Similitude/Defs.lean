/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Scale models (Froude similarity): definitions

The definitions of `Englib.OtherEngineering.Similitude` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409999`
-/

@[expose] public section

namespace Englib

namespace Similitude

/-- Square of the Froude number, from the square of the speed `vSq`.
Over `Rat`, the model's `froudeSq` (`froudeSqQ_eq`). -/
def froudeSqQ (vSq g L : Rat) : Rat := vSq / (g * L)

end Similitude

end Englib
