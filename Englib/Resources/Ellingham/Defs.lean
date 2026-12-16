/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# When a metal oxide can be reduced (Ellingham): definitions

The definitions of `Englib.Resources.Ellingham` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401908`
-/

@[expose] public section

namespace Englib

namespace Ellingham

/-- Gibbs energy change (J/mol) at the temperature `T` (Rat).
Over `Rat`, the model's `gibbs` (`gibbsQ_eq`). -/
def gibbsQ (ΔH ΔS T : Rat) : Rat := ΔH - T * ΔS

/-- Lowest temperature at which the reaction runs.
Over `Rat`, the model's `minTemp` (`minTempQ_eq`). -/
def minTempQ (ΔH ΔS : Rat) : Rat := ΔH / ΔS

end Ellingham

end Englib
