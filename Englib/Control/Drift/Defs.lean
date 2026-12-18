/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# How far a controlled machine can drift: definitions

The definitions of `Englib.Control.Drift` that the checker runs (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace Drift

/-- A control loop with exact data. -/
structure Loop (n : Nat) where
  /-- Nominal matrix. -/
  A : Fin n → Fin n → Rat
  /-- Tolerance of each entry of the matrix. -/
  spread : Fin n → Fin n → Rat
  /-- Largest disturbance at each step. -/
  disturbance : Fin n → Rat
  /-- Largest start. -/
  start : Fin n → Rat
  /-- The claimed box. -/
  box : Fin n → Rat
  /-- Largest allowed distance from the target. -/
  limit : Fin n → Rat

namespace Loop

variable {n : Nat} (c : Loop n)

/-- Meaningful data. The model's `Sound` (`CheckQ_eq`); written by hand. -/
def SoundQ : Prop :=
  (∀ i, 0 ≤ c.start i) ∧ (∀ i, 0 ≤ c.disturbance i) ∧ ∀ i j, 0 ≤ c.spread i j

/-- One step from the box stays in the box. The model's `Stays`, with the sum as a sum of a list
(`CheckQ_eq`); written by hand. -/
def StaysQ : Prop :=
  ∀ i, c.start i ≤ c.box i ∧ c.box i ≤ c.limit i ∧
    (List.ofFn fun j => ((c.A i j).abs + c.spread i j) * c.box j).sum + c.disturbance i ≤ c.box i

/-- **Exact check** of the box. Over `Rat`, the model's `Check` (`CheckQ_eq`); written by hand. -/
def CheckQ : Prop := c.SoundQ ∧ c.StaysQ

instance decidableCheckQ : Decidable c.CheckQ := by unfold CheckQ SoundQ StaysQ; infer_instance

end Loop

end Drift

end Englib
