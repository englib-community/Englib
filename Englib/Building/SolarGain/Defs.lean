/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Solar gain through windows: definitions

The definitions of `Englib.Building.SolarGain` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330206`
-/

@[expose] public section

namespace Englib

namespace SolarGain

/-- Solar gain (W): shading factor `f`, transmittance `g`, area `A` (m²), irradiance `I` (W/m²).
Over `Rat`, the model's `gain` (`gainQ_eq`). -/
def gainQ (f g A I : Rat) : Rat := f * g * A * I

end SolarGain

end Englib
