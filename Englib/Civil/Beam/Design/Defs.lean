/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Exact check of a beam: definitions

The definitions of `Englib.Civil.Beam.Design` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

namespace Beam

/-- How the beam is held. -/
inductive Support where
  /-- On two supports, load `point` at mid span. -/
  | simple
  /-- Held at one end, load `point` at the other. -/
  | cantilever
  deriving DecidableEq, Repr

/-- A beam with its loads and limits, in consistent units. -/
structure Design where
  /-- Supports. -/
  support : Support
  /-- Span. -/
  span : Rat
  /-- Uniform load per unit length. -/
  uniform : Rat
  /-- Point load. -/
  point : Rat
  /-- Young's modulus. -/
  modulus : Rat
  /-- Second moment of area. -/
  inertia : Rat
  /-- Distance from the axis to the farthest fibre. -/
  fibre : Rat
  /-- Largest allowed stress. -/
  stress : Rat
  /-- Largest allowed deflection. -/
  deflection : Rat

namespace Design

variable (d : Design)

/-- Largest bending moment. -/
def maxMoment : Rat :=
  match d.support with
  | .simple => d.uniform * d.span ^ 2 / 8 + d.point * d.span / 4
  | .cantilever => d.uniform * d.span ^ 2 / 2 + d.point * d.span

/-- Largest deflection times `EI`. -/
def maxDeflection : Rat :=
  match d.support with
  | .simple => 5 * d.uniform * d.span ^ 4 / 384 + d.point * d.span ^ 3 / 48
  | .cantilever => d.uniform * d.span ^ 4 / 8 + d.point * d.span ^ 3 / 3

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 < d.span ∧ 0 ≤ d.uniform ∧ 0 ≤ d.point ∧ 0 < d.modulus ∧ 0 < d.inertia ∧ 0 < d.fibre

instance decidableSound : Decidable d.Sound := by unfold Sound; infer_instance

/-- **Exact check** of stress and deflection. -/
def Check : Prop :=
  d.Sound ∧ d.maxMoment * d.fibre ≤ d.stress * d.inertia ∧
    d.maxDeflection ≤ d.deflection * (d.modulus * d.inertia)

instance decidableCheck : Decidable d.Check := by unfold Check; infer_instance

variable {d}

end Design

end Beam

end Englib
