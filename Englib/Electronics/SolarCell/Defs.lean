/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Efficiency of a solar cell: definitions

The definitions of `Englib.Electronics.SolarCell` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400910`
-/

@[expose] public section

namespace Englib

namespace SolarCell

/-- Fill factor: maximum power `Pmax` (W), open-circuit voltage `Voc` (V), short-circuit current
`Isc` (A). Over `Rat`, the model's `fillFactor` (`fillFactorQ_eq`). -/
def fillFactorQ (Pmax Voc Isc : Rat) : Rat := Pmax / (Voc * Isc)

/-- Efficiency for an irradiance `G` (W/m²) and an area `A` (m²).
Over `Rat`, the model's `efficiency` (`efficiencyQ_eq`). -/
def efficiencyQ (Pmax G A : Rat) : Rat := Pmax / (G * A)

end SolarCell

end Englib
