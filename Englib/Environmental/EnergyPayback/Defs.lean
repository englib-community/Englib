/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Energy payback time: definitions

The definitions of `Englib.Environmental.EnergyPayback` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401102`
-/

@[expose] public section

namespace Englib

namespace EnergyPayback

/-- Payback time (years): embodied energy `Ein`, yearly output `Ey`.
Over `Rat`, the model's `payback` (`paybackQ_eq`). -/
def paybackQ (Ein Ey : Rat) : Rat := Ein / Ey

/-- Energy returned over energy invested in `N` years.
Over `Rat`, the model's `returnRatio` (`returnRatioQ_eq`). -/
def returnRatioQ (Ein Ey N : Rat) : Rat := N * Ey / Ein

end EnergyPayback

end Englib
