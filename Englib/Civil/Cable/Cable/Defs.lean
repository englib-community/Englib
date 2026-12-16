/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Cables and arches: definitions

The definitions of `Englib.Civil.Cable.Cable` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

namespace Cable

namespace IsCable

end IsCable

/-- Cable to check. -/
structure Design where
  /-- Span. -/
  span : Rat
  /-- Load per unit of span. -/
  load : Rat
  /-- Horizontal pull. -/
  pull : Rat
  /-- Largest pull the cable can carry, safety factor included. -/
  strength : Rat
  /-- Largest allowed sag. -/
  sag : Rat

namespace Design

variable (c : Design)

/-- **Exact check.** -/
def Check : Prop :=
  0 < c.span ∧ 0 ≤ c.load ∧ 0 < c.pull ∧ 0 ≤ c.strength ∧
    c.pull ^ 2 + (c.load * c.span / 2) ^ 2 ≤ c.strength ^ 2 ∧
    c.load * c.span ^ 2 / (8 * c.pull) ≤ c.sag

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

end Design

end Cable

end Englib
