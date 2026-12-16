/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Osmotic pressure (van 't Hoff): definitions

The definitions of `Englib.FluidThermal.Fluid.Osmosis` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401202`
-/

@[expose] public section

namespace Englib

namespace Osmosis

/-- Osmotic pressure (Pa): van 't Hoff factor `i`, concentration `c` (mol/m³), gas constant `R`
(J/(mol Rat)), temperature `T` (Rat). Over `Rat`, the model's `pressure` (`pressureQ_eq`). -/
def pressureQ (i c R T : Rat) : Rat := i * c * R * T

/-- Water flow per area through a membrane of permeability `A`.
Over `Rat`, the model's `permeate` (`permeateQ_eq`). -/
def permeateQ (A Δp Δπ : Rat) : Rat := A * (Δp - Δπ)

end Osmosis

end Englib
