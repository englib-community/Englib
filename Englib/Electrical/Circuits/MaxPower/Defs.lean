/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Maximum power transfer: definitions

The definitions of `Englib.Electrical.Circuits.MaxPower` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400801`
-/

@[expose] public section

namespace Englib

namespace MaxPower

/-- Power in the load (W) for a source voltage `V` (V), source resistance `r` and load `R` (Ω).
Over `Rat`, the model's `power` (`powerQ_eq`). -/
def powerQ (V r R : Rat) : Rat := V ^ 2 * R / (r + R) ^ 2

/-- Share of the power of the source that reaches the load.
Over `Rat`, the model's `efficiency` (`efficiencyQ_eq`). -/
def efficiencyQ (r R : Rat) : Rat := R / (r + R)

end MaxPower

end Englib
