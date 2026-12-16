/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Saturation.Defs

/-!
# Enzyme kinetics: Michaelis–Menten and competitive inhibition: definitions

The definitions of `Englib.IndustrialBiotech.EnzymeKinetics` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `310601`
-/

@[expose] public section

namespace Englib

/-- An enzyme with maximum rate `V_max` and Michaelis constant `K_m`. -/
structure Enzyme (F : Type) where
  /-- Maximum rate. -/
  Vmax : F
  /-- Michaelis constant (substrate concentration at half the maximum rate). -/
  Km : F

namespace Enzyme

end Enzyme

end Englib
