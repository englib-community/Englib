/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Strain gauges: definitions

The definitions of `Englib.OtherEngineering.StrainGauge` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409902`
-/

@[expose] public section

namespace Englib

namespace StrainGauge

/-- Resistance change (Ω): gauge factor `F`, strain `ε`, resistance `R` (Ω).
Over `Rat`, the model's `change` (`changeQ_eq`). -/
def changeQ (F ε R : Rat) : Rat := F * ε * R

/-- Strain read from the change `dR`. Over `Rat`, the model's `strain` (`strainQ_eq`). -/
def strainQ (F dR R : Rat) : Rat := dR / (F * R)

end StrainGauge

end Englib
