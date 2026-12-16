/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Oxygen for cells in a fermenter: definitions

The definitions of `Englib.IndustrialBiotech.Aeration` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `310602`
-/

@[expose] public section

namespace Englib

namespace Aeration

/-- Oxygen transfer rate (mg/(L h)): `kLa` (1/h), saturation `Cs` and level `C` (mg/L).
Over `Rat`, the model's `transfer` (`transferQ_eq`). -/
def transferQ (kLa Cs C : Rat) : Rat := kLa * (Cs - C)

/-- Steady oxygen level for an uptake rate `our`.
Over `Rat`, the model's `steady` (`steadyQ_eq`). -/
def steadyQ (kLa Cs our : Rat) : Rat := Cs - our / kLa

end Aeration

end Englib
