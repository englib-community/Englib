/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Saturation.Defs

/-!
# Chemostat with Monod kinetics: steady state and washout: definitions

The definitions of `Englib.EnvironmentalBiotech.Chemostat` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `410399`
-/

@[expose] public section

namespace Englib

/-- Parameters of a chemostat with Monod kinetics. -/
structure Chemostat (F : Type) where
  /-- Maximum specific growth rate. -/
  muMax : F
  /-- Half-saturation constant. -/
  Ks : F
  /-- Yield (biomass per substrate). -/
  Y : F
  /-- Dilution rate (flow / volume). -/
  D : F
  /-- Feed substrate concentration. -/
  Sin : F

namespace Chemostat

variable {c}

end Chemostat

end Englib
