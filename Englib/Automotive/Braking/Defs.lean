/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Stopping a car: definitions

The definitions of `Englib.Automotive.Braking` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400204`
-/

@[expose] public section

namespace Englib

namespace Braking

/-- Distance covered after a time `t` of braking: speed `v`, slowing down `a`.
Over `Rat`, the model's `travel` (`travelQ_eq`). -/
def travelQ (v a t : Rat) : Rat := v * t - a * t ^ 2 / 2

/-- Car to check. -/
structure Design where
  /-- Largest speed. -/
  speed : Rat
  /-- Longest reaction time. -/
  reaction : Rat
  /-- Smallest slowing down (grip times gravity). -/
  slowing : Rat
  /-- Free distance. -/
  distance : Rat

namespace Design

variable (c : Design)

/-- Longest stopping distance. -/
def stopping : Rat := c.speed * c.reaction + c.speed ^ 2 / (2 * c.slowing)

/-- **Exact check.** -/
def Check : Prop :=
  0 ≤ c.speed ∧ 0 ≤ c.reaction ∧ 0 < c.slowing ∧ c.stopping ≤ c.distance

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

end Design

end Braking

end Englib
