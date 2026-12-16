/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Biofilter loading: definitions

The definitions of `Englib.EnvironmentalBiotech.Biofilter` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `410303`
-/

@[expose] public section

namespace Englib

namespace Biofilter

/-- Empty-bed residence time (s): bed `V` (m³), flow `Q` (m³/s).
Over `Rat`, the model's `residence` (`residenceQ_eq`). -/
def residenceQ (V Q : Rat) : Rat := V / Q

/-- Mass loading (g/(m³ s)): inlet concentration `C₀` (g/m³).
Over `Rat`, the model's `loading` (`loadingQ_eq`). -/
def loadingQ (Q C₀ V : Rat) : Rat := Q * C₀ / V

end Biofilter

end Englib
