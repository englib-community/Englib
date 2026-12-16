/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Controllers with three actions (PID): definitions

The definitions of `Englib.Control.PID` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace PID

/-- Loop: plant between limits, and gains. -/
structure Loop where
  /-- Smallest mass. -/
  massLow : Rat
  /-- Largest mass. -/
  massHigh : Rat
  /-- Smallest damping of the plant. -/
  damping : Rat
  /-- Smallest stiffness of the plant. -/
  stiffness : Rat
  /-- Gain on the error. -/
  kp : Rat
  /-- Gain on the sum of the error. -/
  ki : Rat
  /-- Gain on the rate of the error. -/
  kd : Rat

namespace Loop

variable (c : Loop)

/-- **Exact check.** -/
def Check : Prop :=
  0 < c.massLow ∧ c.massLow ≤ c.massHigh ∧ 0 < c.damping + c.kd ∧ 0 < c.stiffness + c.kp ∧
    0 < c.ki ∧ c.massHigh * c.ki < (c.damping + c.kd) * (c.stiffness + c.kp)

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

end Loop

end PID

end Englib
