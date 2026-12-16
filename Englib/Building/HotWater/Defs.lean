/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Domestic hot water energy: definitions

The definitions of `Englib.Building.HotWater` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330206`
-/

@[expose] public section

namespace Englib

namespace HotWater

/-- Energy used (J): mass `m` (kg), specific heat `c` (J/(kg Rat)), rise `dT` (Rat), efficiency `η`.
Over `Rat`, the model's `energy` (`energyQ_eq`). -/
def energyQ (m c dT η : Rat) : Rat := m * c * dT / η

end HotWater

end Englib
