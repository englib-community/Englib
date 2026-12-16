/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Life of a landfill: definitions

The definitions of `Englib.Environmental.Landfill` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401106`
-/

@[expose] public section

namespace Englib

namespace Landfill

/-- Years until full: volume `V` (m³), density `ρ` (t/m³), waste `W` (t/year), share recycled `r`.
 Over `Rat`, the model's `life` (`lifeQ_eq`). -/
def lifeQ (V ρ W r : Rat) : Rat := V * ρ / (W * (1 - r))

end Landfill

end Englib
