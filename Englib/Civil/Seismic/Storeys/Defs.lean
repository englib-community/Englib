/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Buildings shaken sideways: definitions

The definitions of `Englib.Civil.Seismic.Storeys` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400506`
-/

@[expose] public section

namespace Englib

namespace Seismic

/-- Building pushed sideways. -/
structure Building where
  /-- Number of floors. -/
  floors : Nat
  /-- Side force on each floor. -/
  force : Nat → Rat
  /-- Side stiffness of each storey. -/
  stiffness : Nat → Rat
  /-- Side strength of each storey. -/
  strength : Nat → Rat
  /-- Largest allowed drift of each storey. -/
  drift : Nat → Rat

namespace Building

variable (b : Building)

/-- Force in a storey: the side forces of the floors from `i` up. Over `Rat`, the model's
`shear` (`shearQ_eq`); written by hand. -/
def shearQ (i : Nat) : Rat := (List.ofFn fun (k : Fin (b.floors - i)) => b.force (i + k)).sum

/-- **Exact check.** Over `Rat`, the model's `Check` (`CheckQ_eq`); written by hand. -/
def CheckQ : Prop :=
  ∀ i < b.floors, 0 < b.stiffness i ∧ (b.shearQ i).abs ≤ b.strength i ∧
    (b.shearQ i).abs ≤ b.stiffness i * b.drift i

instance decidableCheckQ : Decidable b.CheckQ := by unfold CheckQ; infer_instance

end Building

end Seismic

end Englib

