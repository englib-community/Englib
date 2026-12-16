/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Exit width: definitions

The definitions of `Englib.Building.Egress` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330299`
-/

@[expose] public section

namespace Englib

namespace Egress

/-- People served by a total exit width `W` at `w` per person: `W / w`.
Over `Rat`, the model's `capacity` (`capacityQ_eq`). -/
def capacityQ (W w : Rat) : Rat := W / w

end Egress

end Englib
