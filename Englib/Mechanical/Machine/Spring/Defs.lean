/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module


/-!
# Coil springs: definitions

The definitions of `Englib.Mechanical.Machine.Spring` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib

namespace Spring

/-- Coil spring to check. -/
structure Design where
  /-- Largest force. -/
  force : Rat
  /-- Diameter of the coil (middle of the wire). -/
  coil : Rat
  /-- Diameter of the wire. -/
  wire : Rat
  /-- Number of active turns. -/
  turns : Rat
  /-- Shear modulus. -/
  modulus : Rat
  /-- Correction for the curved wire, at least 1. -/
  correction : Rat
  /-- Allowed shear stress. -/
  allowed : Rat
  /-- Room between the coils: largest change of length. -/
  room : Rat

/-- A number below `π`: the first decimals, cut. -/
def piLow : Rat := 314 / 100

namespace Design

variable (c : Design)

/-- Stress, rounded up. -/
def stress : Rat := c.correction * (8 * c.force * c.coil) / (piLow * c.wire ^ 3)

/-- Change of length. -/
def stretch : Rat := 8 * c.force * c.coil ^ 3 * c.turns / (c.modulus * c.wire ^ 4)

/-- The inputs are in their meaning. -/
def Sound : Prop :=
  0 ≤ c.force ∧ 0 < c.wire ∧ c.wire < c.coil ∧ 0 < c.turns ∧ 0 < c.modulus ∧ 1 ≤ c.correction

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- **Exact check.** -/
def Check : Prop := c.Sound ∧ c.stress ≤ c.allowed ∧ c.stretch ≤ c.room

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

end Design

end Spring

end Englib
