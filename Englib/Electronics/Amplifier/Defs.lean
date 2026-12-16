/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Amplifiers with feedback: definitions

The definitions of `Englib.Electronics.Amplifier` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400901`
-/

@[expose] public section

namespace Englib

namespace Amplifier

/-- Amplifier to check. -/
structure Design where
  /-- Smallest gain of the amplifier alone. -/
  alone : Rat
  /-- Smallest resistance to ground. -/
  rLow : Rat
  /-- Largest resistance to ground. -/
  rHigh : Rat
  /-- Smallest feedback resistance. -/
  sLow : Rat
  /-- Largest feedback resistance. -/
  sHigh : Rat
  /-- Smallest allowed gain of the circuit. -/
  low : Rat
  /-- Largest allowed gain of the circuit. -/
  high : Rat

namespace Design

variable (c : Design)

/-- The inputs are in their meaning. -/
def Sound : Prop :=
  0 < c.alone ∧ 0 < c.rLow ∧ c.rLow ≤ c.rHigh ∧ 0 < c.sLow ∧ c.sLow ≤ c.sHigh ∧ 0 < c.low ∧
    0 < c.high

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- Inverse of the lowest gain. -/
def worstLow : Rat := 1 / c.alone + c.rHigh / (c.rHigh + c.sLow)

/-- Inverse of the highest gain. -/
def worstHigh : Rat := c.rLow / (c.rLow + c.sHigh)

/-- **Exact check.** -/
def Check : Prop := c.Sound ∧ c.low * c.worstLow ≤ 1 ∧ 1 ≤ c.high * c.worstHigh

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

end Design

end Amplifier

end Englib
