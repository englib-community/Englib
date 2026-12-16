/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Health risk of a contaminant: definitions

The definitions of `Englib.Environmental.HazardQuotient` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401104`
-/

@[expose] public section

namespace Englib

namespace HazardQuotient

/-- Average daily dose (mg/(kg day)): concentration `C` (mg/L), intake `IR` (L/day), frequency
`EF` (days/year), duration `ED` (years), body weight `BW` (kg), averaging time `AT` (days).
Over `Rat`, the model's `dose` (`doseQ_eq`). -/
def doseQ (C IR EF ED BW AT : Rat) : Rat := C * IR * EF * ED / (BW * AT)

/-- Hazard quotient. Over `Rat`, the model's `hazard` (`hazardQ_eq`). -/
def hazardQ (d RfD : Rat) : Rat := d / RfD

/-- Concentration giving a quotient of 1. Over `Rat`, the model's `safeConc` (`safeConcQ_eq`). -/
def safeConcQ (RfD IR EF ED BW AT : Rat) : Rat := RfD * BW * AT / (IR * EF * ED)

end HazardQuotient

end Englib
