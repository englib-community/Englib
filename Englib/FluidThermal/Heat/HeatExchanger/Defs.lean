/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validity

/-!
# Heat exchangers with two streams: definitions

The definitions of `Englib.FluidThermal.Heat.HeatExchanger` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401299`
-/

@[expose] public section

namespace Englib

namespace Thermal

/-- How the cold stream flows. -/
inductive Arrangement where
  /-- Same way as the hot stream. -/
  | parallel
  /-- Opposite way. -/
  | counter
  deriving DecidableEq, Repr

namespace Arrangement

/-- Direction of the cold stream. -/
def sign : Arrangement → Rat
  | parallel => 1
  | counter => -1

/-- Where the cold stream enters. -/
def inlet : Arrangement → Rat
  | parallel => 0
  | counter => 1

end Arrangement

namespace Exchange

end Exchange

/-- A heat exchanger. Consistent units. -/
structure Exchanger where
  /-- How the cold stream flows. -/
  arrangement : Arrangement
  /-- Heat capacity flow of the hot stream (mass flow times heat capacity). -/
  hotFlow : Rat
  /-- Heat capacity flow of the cold stream. -/
  coldFlow : Rat
  /-- Conductance of the wall, dirt included. -/
  conductance : Rat
  /-- Inlet temperature of the hot stream. -/
  hot : Rat
  /-- Inlet temperature of the cold stream. -/
  cold : Rat

namespace Exchanger

variable (x : Exchanger)

/-- Physically meaningful data. -/
def Sound : Prop := 0 < x.hotFlow ∧ 0 < x.coldFlow ∧ 0 < x.conductance ∧ x.cold < x.hot

instance decidableSound : Decidable x.Sound := by unfold Sound; infer_instance

/-- Difference at the inlet of the hot stream, for the heat `q`. -/
def first (q : Rat) : Rat :=
  match x.arrangement with
  | .parallel => x.hot - x.cold
  | .counter => x.hot - x.cold - q / x.coldFlow

/-- Difference at the other end. -/
def last (q : Rat) : Rat :=
  match x.arrangement with
  | .parallel => x.hot - x.cold - (q / x.hotFlow + q / x.coldFlow)
  | .counter => x.hot - x.cold - q / x.hotFlow

/-- Enough heat: exact, without logarithm. -/
def Enough (needed : Rat) : Prop :=
  0 ≤ needed ∧ 0 < x.first needed ∧ 0 < x.last needed ∧
    needed ^ 2 ≤ x.conductance ^ 2 * (x.first needed * x.last needed)

instance decidableEnough (needed : Rat) : Decidable (x.Enough needed) := by
  unfold Enough; infer_instance

/-- **Exact check**: in the range of the tests, and enough heat. -/
def Check (tests : List Validity.Point) (use : Validity.Point) (needed : Rat) : Prop :=
  Validity.InHull tests use ∧ x.Sound ∧ x.Enough needed

instance decidableCheck (tests : List Validity.Point) (use : Validity.Point) (needed : Rat) :
    Decidable (x.Check tests use needed) := by unfold Check; infer_instance

variable {x}

end Exchanger

end Thermal

end Englib
