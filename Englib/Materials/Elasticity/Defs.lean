/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Elastic solids: definitions

The definitions of `Englib.Materials.Elasticity` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401699`
-/

@[expose] public section

namespace Englib

namespace Elastic

/-- Strain along the stress `s`, with the stresses `t` and `u` across.
Over `Rat`, the model's `strain` (`strainQ_eq`). -/
def strainQ (E ν s t u : Rat) : Rat := (s - ν * (t + u)) / E

/-- Stored energy per unit volume. Over `Rat`, the model's `energy` (`energyQ_eq`). -/
def energyQ (E ν s t u : Rat) : Rat :=
  (s * strainQ E ν s t u + t * strainQ E ν t u s + u * strainQ E ν u s t) / 2

end Elastic

end Englib
