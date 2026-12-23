/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Flow through a packed bed (Ergun): definitions

The definitions of `Englib.Chemical.PackedBed` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400406`
-/

@[expose] public section

namespace Englib

namespace PackedBed

/-- Ergun's viscous constant (LA-UR-24-32687, Eq. (18)). -/
def ergunA : Rat := 150

/-- Ergun's inertial constant (LA-UR-24-32687, Eq. (18)). -/
def ergunB : Rat := 7 / 4

/-- Pressure drop per length (Pa/m): constants `a`, `b`, viscosity `μ` (Pa s), density `ρ`
(kg/m³), void fraction `ε`, particle size `d` (m), superficial speed `v` (m/s).
Over `Rat`, the model's `gradient` (`gradientQ_eq`). -/
def gradientQ (a b μ ρ ε d v : Rat) : Rat :=
  a * μ * (1 - ε) ^ 2 * v / (ε ^ 3 * d ^ 2) + b * (1 - ε) * ρ * v ^ 2 / (ε ^ 3 * d)

end PackedBed

end Englib
