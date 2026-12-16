/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Carbon capture at a power plant: definitions

The definitions of `Englib.Chemical.CarbonCapture` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400401`
-/

@[expose] public section

namespace Englib

namespace CarbonCapture

/-- Emissions per useful MWh: `e` per gross MWh, captured share `c`, energy penalty `p`.
Over `Rat`, the model's `intensity` (`intensityQ_eq`). -/
def intensityQ (e c p : Rat) : Rat := e * (1 - c) / (1 - p)

end CarbonCapture

end Englib
