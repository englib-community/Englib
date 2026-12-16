/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Box model of urban air: definitions

The definitions of `Englib.Environmental.BoxModel` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401101`
-/

@[expose] public section

namespace Englib

namespace BoxModel

/-- Concentration (g/m³): background `Cb`, emission flux `q` (g/(m² s)), length `L` (m), wind `u`
(m/s), mixing height `H` (m). Over `Rat`, the model's `concentration` (`concentrationQ_eq`). -/
def concentrationQ (Cb q L u H : Rat) : Rat := Cb + q * L / (u * H)

end BoxModel

end Englib
