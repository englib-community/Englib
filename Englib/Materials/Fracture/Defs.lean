/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Cracks: linear elastic fracture: definitions

The definitions of `Englib.Materials.Fracture` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401699`
-/

@[expose] public section

namespace Englib

namespace Fracture

/-- A crack in a part. -/
structure Crack where
  /-- Shape factor. -/
  shape : Rat
  /-- Largest stress. -/
  stress : Rat
  /-- Largest size of the crack. -/
  size : Rat
  /-- Toughness of the material. -/
  toughness : Rat

/-- Rational upper bound of `π` (Mathlib's `Real.pi_lt_d4`). -/
def piUpper : Rat := 31416 / 10000

namespace Crack

variable (c : Crack)

/-- **Exact check**, without square root. -/
def Check : Prop :=
  0 ≤ c.shape ∧ 0 ≤ c.stress ∧ 0 ≤ c.size ∧ 0 ≤ c.toughness ∧
    c.shape ^ 2 * c.stress ^ 2 * (piUpper * c.size) ≤ c.toughness ^ 2

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

end Crack

end Fracture

end Englib
