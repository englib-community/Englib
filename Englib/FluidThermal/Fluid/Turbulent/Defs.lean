/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validity

/-!
# Turbulent flow in pipes: definitions

The definitions of `Englib.FluidThermal.Fluid.Turbulent` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401213`
-/

@[expose] public section

namespace Englib

namespace Fluid

/-- Head loss: friction factor `f`, length `L`, diameter `D`, mean speed `V`, gravity `g`.
Over `Rat`, the model's `headLoss` (`headLossQ_eq`). -/
def headLossQ (f L D V g : Rat) : Rat := f * (L / D) * (V ^ 2 / (2 * g))

/-- A pipe with turbulent flow, in consistent units. -/
structure TurbulentPipe where
  /-- Upper bound of the friction factor, from tests. -/
  friction : Rat
  /-- Length. -/
  length : Rat
  /-- Diameter. -/
  diameter : Rat
  /-- Size of the bumps of the wall. -/
  roughness : Rat
  /-- Mean speed. -/
  speed : Rat
  /-- Kinematic viscosity. -/
  viscosity : Rat
  /-- Gravity. -/
  gravity : Rat
  /-- Largest allowed head loss. -/
  allowed : Rat

namespace TurbulentPipe

variable (p : TurbulentPipe)

/-- Reynolds number. -/
def reynolds : Rat := p.speed * p.diameter / p.viscosity

/-- Relative roughness. -/
def relativeRoughness : Rat := p.roughness / p.diameter

/-- Conditions of use, computed from the data. -/
def use (others : Validity.Point) : Validity.Point :=
  ("reynolds", p.reynolds) :: ("roughness", p.relativeRoughness) :: others

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 ≤ p.friction ∧ 0 ≤ p.length ∧ 0 < p.diameter ∧ 0 ≤ p.roughness ∧ 0 < p.speed ∧
    0 < p.viscosity ∧ 0 < p.gravity

instance decidableSound : Decidable p.Sound := by unfold Sound; infer_instance

/-- **Exact check**, inside the tests. -/
def Check (tests : List Validity.Point) (others : Validity.Point) : Prop :=
  Validity.InHull tests (p.use others) ∧ p.Sound ∧
    headLossQ p.friction p.length p.diameter p.speed p.gravity ≤ p.allowed

instance decidableCheck (tests : List Validity.Point) (others : Validity.Point) :
    Decidable (p.Check tests others) := by unfold Check; infer_instance

variable {p} {tests : List Validity.Point} {others : Validity.Point}

end TurbulentPipe

end Fluid

end Englib
