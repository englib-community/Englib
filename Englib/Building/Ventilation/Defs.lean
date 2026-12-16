/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Ventilation: definitions

The definitions of `Englib.Building.Ventilation` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330206`
-/

@[expose] public section

namespace Englib

namespace Ventilation

/-- Required flow `max (n V) (q p)` (m³/h). Over `Rat`, the model's `required` (`requiredQ_eq`). -/
def requiredQ (n V q p : Rat) : Rat := max (n * V) (q * p)

/-- Air changes per hour `Q / V`. Over `Rat`, the model's `ach` (`achQ_eq`). -/
def achQ (Q V : Rat) : Rat := Q / V

end Ventilation

end Englib
