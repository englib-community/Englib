/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Langmuir biosorption: definitions

The definitions of `Englib.EnvironmentalBiotech.Langmuir` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `410303`
-/

@[expose] public section

namespace Englib

namespace Langmuir

/-- Uptake per mass: capacity `qm`, affinity `b`, concentration `C`.
Over `Rat`, the model's `uptake` (`uptakeQ_eq`). -/
def uptakeQ (qm b C : Rat) : Rat := qm * b * C / (1 + b * C)

end Langmuir

end Englib
