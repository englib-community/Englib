/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Solar power and batteries: definitions

The definitions of `Englib.Electrical.Power.Storage` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400804`
-/

@[expose] public section

namespace Englib

namespace Storage

section Field

/-- Power of panels: area, light per unit area, efficiency.
Over `Rat`, the model's `panel` (`panelQ_eq`). -/
def panelQ (A G e : Rat) : Rat := A * G * e

end Field

/-- One step of a schedule (energies). -/
structure Hour where
  /-- Solar energy available, at least. -/
  solar : Rat
  /-- Demand, at most. -/
  demand : Rat
  /-- Energy bought. -/
  bought : Rat
  /-- Energy sent to the battery. -/
  charge : Rat
  /-- Energy taken from the battery. -/
  discharge : Rat

/-- Stored energy after one step: efficiencies `a` (in) and `b` (out). -/
def next (a b level : Rat) (h : Hour) : Rat := level + a * h.charge - h.discharge / b

/-- Stored energy after a schedule. -/
def level (a b start : Rat) (l : List Hour) : Rat := l.foldl (next a b) start

/-- Panels, a battery and consumers, with a schedule. -/
structure Plant where
  /-- Efficiency into the battery. -/
  into : Rat
  /-- Efficiency out of the battery. -/
  out : Rat
  /-- Energy at the start. -/
  start : Rat
  /-- Reserve: lowest allowed energy. -/
  reserve : Rat
  /-- Capacity: highest allowed energy. -/
  capacity : Rat
  /-- Largest energy into the battery in a step. -/
  maxCharge : Rat
  /-- Largest energy out of the battery in a step. -/
  maxDischarge : Rat
  /-- Largest energy bought in a step. -/
  maxBought : Rat
  /-- The schedule. -/
  hours : List Hour

namespace Plant

variable (p : Plant)

/-- A step is possible and meets the demand. -/
def StepOk (h : Hour) : Prop :=
  0 ≤ h.solar ∧ 0 ≤ h.demand ∧ 0 ≤ h.bought ∧ 0 ≤ h.charge ∧ 0 ≤ h.discharge ∧
    h.bought ≤ p.maxBought ∧ h.charge ≤ p.maxCharge ∧ h.discharge ≤ p.maxDischarge ∧
    h.demand + h.charge ≤ h.solar + h.bought + h.discharge

instance decidableStepOk (h : Hour) : Decidable (p.StepOk h) := by unfold StepOk; infer_instance

/-- The energy after the first `m` steps. -/
def after (m : Nat) : Rat := level p.into p.out p.start (p.hours.take m)

/-- Physically meaningful data. -/
def Sound : Prop := 0 < p.into ∧ p.into ≤ 1 ∧ 0 < p.out ∧ p.out ≤ 1 ∧ 0 ≤ p.reserve

instance decidableSound : Decidable p.Sound := by unfold Sound; infer_instance

/-- **Exact check** of the schedule. The battery ends at least as full as it started. -/
def Check : Prop :=
  p.Sound ∧ (∀ h ∈ p.hours, p.StepOk h) ∧
    (∀ m < p.hours.length + 1, p.reserve ≤ p.after m ∧ p.after m ≤ p.capacity) ∧
    p.start ≤ p.after p.hours.length

instance decidableCheck : Decidable p.Check := by unfold Check; infer_instance

variable {p}

end Plant

end Storage

end Englib
