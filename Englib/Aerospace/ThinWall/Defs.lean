/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Twisting a thin-walled tube (Bredt): definitions

The definitions of `Englib.Aerospace.ThinWall` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400102`
-/

@[expose] public section

namespace Englib

namespace ThinWall

/-- Shear flow (N/m): torque `T` (N m), enclosed area `A` (m²).
Over `Rat`, the model's `shearFlow` (`shearFlowQ_eq`). -/
def shearFlowQ (T A : Rat) : Rat := T / (2 * A)

/-- Shear stress (Pa) for a wall thickness `t` (m).
Over `Rat`, the model's `shearStress` (`shearStressQ_eq`). -/
def shearStressQ (T A t : Rat) : Rat := shearFlowQ T A / t

end ThinWall

end Englib
