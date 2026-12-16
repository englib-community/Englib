/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Water.Balance.Defs
public import Englib.Core.Validity

/-!
# Steam generator: definitions

The definitions of `Englib.Resources.Nuclear.SteamGenerator` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- A steam generator. Consistent units. -/
structure SteamGenerator where
  /-- Heat capacity flow of the hot water (mass flow times heat capacity). -/
  flow : Rat
  /-- Conductance: heat transfer coefficient times area. -/
  cond : Rat
  /-- Inlet temperature of the hot water. -/
  hot : Rat
  /-- Boiling temperature outside the tubes. -/
  sat : Rat

namespace SteamGenerator

variable (g : SteamGenerator)

/-- Physically meaningful data. -/
def Sound : Prop := 0 < g.flow ∧ 0 < g.cond ∧ g.sat < g.hot

instance decidableSound : Decidable g.Sound := by unfold Sound; infer_instance

variable {g}

variable (g)

/-- Rational lower bound of the heat. -/
def guaranteed : Rat := g.flow * (g.hot - g.sat) * (g.cond / (g.flow + g.cond))

variable {g}

/-- Exact check: in the range of the tests, and enough guaranteed heat. -/
def Check (g : SteamGenerator) (tests : List Validity.Point) (use : Validity.Point)
    (needed : Rat) : Prop :=
  Validity.InHull tests use ∧ g.Sound ∧ needed ≤ g.guaranteed

instance decidableCheck (g : SteamGenerator) (tests : List Validity.Point)
    (use : Validity.Point) (needed : Rat) :
    Decidable (g.Check tests use needed) := by
  unfold Check; infer_instance

end SteamGenerator

/-- Steam flow made by heat `Q`, when each unit of mass takes `gain`. -/
def steamFlow (Q gain : Rat) : Rat := Q / gain

end Nuclear

end Englib
