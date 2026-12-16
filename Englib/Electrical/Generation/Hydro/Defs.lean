/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Water turbines: definitions

The definitions of `Englib.Electrical.Generation.Hydro` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400803`
-/

@[expose] public section

namespace Englib

namespace Hydro

/-- Power (W): efficiency `η`, water density `ρ` (kg/m³), gravity `g` (m/s²), flow `Q` (m³/s),
net head `H` (m). Over `Rat`, the model's `power` (`powerQ_eq`). -/
def powerQ (η ρ g Q H : Rat) : Rat := η * ρ * g * Q * H

/-- Net head (m) with a pipe loss `k Q²` from the gross head `H`.
Over `Rat`, the model's `netHead` (`netHeadQ_eq`). -/
def netHeadQ (H k Q : Rat) : Rat := H - k * Q ^ 2

end Hydro

end Englib
