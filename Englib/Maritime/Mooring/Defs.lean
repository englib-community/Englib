/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Wind load on a moored ship: definitions

The definitions of `Englib.Maritime.Mooring` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401503`
-/

@[expose] public section

namespace Englib

namespace Mooring

/-- Force (N): coefficient `C`, air density `ρ` (kg/m³), area `A` (m²), wind `v` (m/s).
Over `Rat`, the model's `windLoad` (`windLoadQ_eq`). -/
def windLoadQ (C ρ A v : Rat) : Rat := C * ρ * A * v ^ 2 / 2

end Mooring

end Englib
