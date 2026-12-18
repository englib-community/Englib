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

end Englib

namespace Englib

namespace Enzyme

variable {e : Enzyme Rat} {S : Rat}

/-- Michaelis–Menten rate. Over `Rat`, the model's `rate` (`rateQ_eq`). -/
def rateQ (e : Enzyme Rat) (S : Rat) : Rat := saturationQ e.Vmax e.Km S

/-- Rate with a competitive inhibitor at concentration `I` (constant `K_i`).
Over `Rat`, the model's `inhibitedRate` (`inhibitedRateQ_eq`). -/
def inhibitedRateQ (e : Enzyme Rat) (I Ki S : Rat) : Rat :=
  saturationQ e.Vmax (e.Km * (1 + I / Ki)) S

end Enzyme

end Englib
