/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Belt conveyor capacity: definitions

The definitions of `Englib.OtherEngineering.Conveyor` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409903`
-/

@[expose] public section

namespace Englib

namespace Conveyor

/-- Mass flow `ρ A v` (kg/s): bulk density `ρ`, filled cross-section `A`, belt speed `v`.
Over `Rat`, the model's `flow` (`flowQ_eq`). -/
def flowQ (ρ A v : Rat) : Rat := ρ * A * v

end Conveyor

end Englib
