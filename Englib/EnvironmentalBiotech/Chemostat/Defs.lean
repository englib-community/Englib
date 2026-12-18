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

end Englib

namespace Englib

namespace Chemostat

variable (c : Chemostat Rat)

/-- Specific growth rate `μ(S)`. Over `Rat`, the model's `mu` (`muQ_eq`). -/
def muQ (S : Rat) : Rat := saturationQ c.muMax c.Ks S

/-- Substrate balance `D (S_in − S) − μ(S) X / Y`. Over `Rat`, the model's `dS` (`dSQ_eq`). -/
def dSQ (S X : Rat) : Rat := c.D * (c.Sin - S) - c.muQ S * X / c.Y

/-- Biomass balance `(μ(S) − D) X`. Over `Rat`, the model's `dX` (`dXQ_eq`). -/
def dXQ (S X : Rat) : Rat := (c.muQ S - c.D) * X

/-- Substrate at the steady state with biomass, `K_s D / (μ_max − D)`.
Over `Rat`, the model's `sStar` (`sStarQ_eq`). -/
def sStarQ : Rat := c.Ks * c.D / (c.muMax - c.D)

/-- Biomass at the steady state with biomass, `Y (S_in − S*)`.
Over `Rat`, the model's `xStar` (`xStarQ_eq`). -/
def xStarQ : Rat := c.Y * (c.Sin - c.sStarQ)

variable {c}

end Chemostat

end Englib
