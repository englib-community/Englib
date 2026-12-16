/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Pollutant balance of a lake: definitions

The definitions of `Englib.Environmental.LakeBalance` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401199`
-/

@[expose] public section

namespace Englib

namespace LakeBalance

/-- Concentration (g/m³): load `W` (g/day), outflow `Q` (m³/day), decay `k` (1/day), volume `V`
(m³). Over `Rat`, the model's `concentration` (`concentrationQ_eq`). -/
def concentrationQ (W Q k V : Rat) : Rat := W / (Q + k * V)

end LakeBalance

end Englib
