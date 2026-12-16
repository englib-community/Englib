/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# A stable step for flow simulations (upwind scheme): definitions

The definitions of `Englib.FluidThermal.Numerics.Upwind` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401204`
-/

@[expose] public section

namespace Englib

namespace Upwind

/-- One update: Courant number `ν`, upstream value `uL`, cell value `u`.
Over `Rat`, the model's `step` (`stepQ_eq`). -/
def stepQ (ν uL u : Rat) : Rat := u - ν * (u - uL)

end Upwind

end Englib
