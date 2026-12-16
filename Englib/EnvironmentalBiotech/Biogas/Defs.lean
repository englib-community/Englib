/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Biogas: definitions

The definitions of `Englib.EnvironmentalBiotech.Biogas` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `410303`
-/

@[expose] public section

namespace Englib

namespace Biogas

/-- Methane `VS B` (m³). Over `Rat`, the model's `methane` (`methaneQ_eq`). -/
def methaneQ (VS B : Rat) : Rat := VS * B

/-- Energy `VS B H` (MJ). Over `Rat`, the model's `energy` (`energyQ_eq`). -/
def energyQ (VS B H : Rat) : Rat := methaneQ VS B * H

end Biogas

end Englib
