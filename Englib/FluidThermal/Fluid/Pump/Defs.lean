/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validity

/-!
# Pumps: definitions

The definitions of `Englib.FluidThermal.Fluid.Pump` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401209`
-/

@[expose] public section

namespace Englib

namespace Fluid

/-- A pump with its pipes. Heads in length of fluid, consistent units. -/
structure Pump where
  /-- Head of the pump without flow, from the tests. -/
  shutoff : Rat
  /-- Fall of the head: the curve is `shutoff - fall * Q²`. -/
  fall : Rat
  /-- Largest error of the curve. -/
  curveError : Rat
  /-- Height to overcome. -/
  static : Rat
  /-- Resistance of the pipes: the loss is `loss * Q²`. -/
  loss : Rat
  /-- Largest error of the head asked by the pipes. -/
  pipeError : Rat
  /-- Suction head above boiling (NPSH), without flow. -/
  suction : Rat
  /-- Resistance of the suction pipe. -/
  suctionLoss : Rat
  /-- Largest suction head that the pump requires in the bracket. -/
  required : Rat
  /-- Margin on the suction head. -/
  margin : Rat
  /-- Weight of the fluid per unit volume. -/
  weight : Rat
  /-- Smallest efficiency in the bracket. -/
  efficiency : Rat
  /-- Power of the motor. -/
  motor : Rat
  /-- Start of the bracket of the flow. -/
  lo : Rat
  /-- End of the bracket. -/
  hi : Rat

namespace Pump

variable (p : Pump)

/-- Pump curve. -/
def curve (q : Rat) : Rat := p.shutoff - p.fall * q ^ 2

/-- Head asked by the pipes. -/
def pipes (q : Rat) : Rat := p.static + p.loss * q ^ 2

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 ≤ p.fall ∧ 0 ≤ p.curveError ∧ 0 ≤ p.loss ∧ 0 ≤ p.pipeError ∧ 0 ≤ p.suctionLoss ∧
    0 ≤ p.margin ∧ 0 < p.weight ∧ 0 < p.efficiency ∧ p.efficiency ≤ 1 ∧ 0 < p.lo ∧ p.lo ≤ p.hi

instance decidableSound : Decidable p.Sound := by unfold Sound; infer_instance

/-- The bracket holds, errors included. -/
def Bracket : Prop :=
  p.pipes p.lo + p.pipeError ≤ p.curve p.lo - p.curveError ∧
    p.curve p.hi + p.curveError ≤ p.pipes p.hi - p.pipeError

instance decidableBracket : Decidable p.Bracket := by unfold Bracket; infer_instance

/-- Enough suction head at the largest flow. -/
def Suction : Prop := p.required + p.margin ≤ p.suction - p.suctionLoss * p.hi ^ 2

instance decidableSuction : Decidable p.Suction := by unfold Suction; infer_instance

/-- Motor strong enough. -/
def Motor : Prop := p.weight * p.hi * (p.curve p.lo + p.curveError) ≤ p.motor * p.efficiency

instance decidableMotor : Decidable p.Motor := by unfold Motor; infer_instance

/-- **Exact check**: both ends of the bracket are between two tests. -/
def Check (tests : List Validity.Point) (others : Validity.Point) : Prop :=
  (Validity.InHull tests (("flow", p.lo) :: others) ∧
    Validity.InHull tests (("flow", p.hi) :: others)) ∧
  p.Sound ∧ p.Bracket ∧ p.Suction ∧ p.Motor

instance decidableCheck (tests : List Validity.Point) (others : Validity.Point) :
    Decidable (p.Check tests others) := by unfold Check; infer_instance

end Pump

end Fluid

end Englib
