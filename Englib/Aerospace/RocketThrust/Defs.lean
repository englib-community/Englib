/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Rocket thrust: definitions

The definitions of `Englib.Aerospace.RocketThrust` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400107`
-/

@[expose] public section

namespace Englib

namespace RocketThrust

/-- Thrust (N): mass flow `m` (kg/s), exhaust speed `ve` (m/s), exit pressure `pe` (Pa), ambient
pressure `pa` (Pa), exit area `Ae` (m²). Over `Rat`, the model's `thrust` (`thrustQ_eq`). -/
def thrustQ (m ve pe pa Ae : Rat) : Rat := m * ve + (pe - pa) * Ae

end RocketThrust

end Englib
