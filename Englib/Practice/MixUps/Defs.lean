/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Mix-ups: definitions

The definitions of `Englib.Practice.MixUps` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.MixUps

/-- Which way round a part can go. -/
inductive Way where
  /-- It works either way round. -/
  | any
  /-- It fits one way only. -/
  | keyed
  /-- Its direction matters, but nothing stops the wrong way. -/
  | unkeyed
  deriving DecidableEq, Repr, Inhabited

variable {n : Nat}

/-- **The exact check.** In each zone, `rep` gives back each part from its key; no part is
`unkeyed`. -/
def Check (key : Fin n → String) (way : Fin n → Way) (zones : Array (Array (Fin n)))
    (rep : Nat → String → Fin n) : Prop :=
  (∀ z ∈ List.range zones.size, ∀ a ∈ zones.getD z #[], rep z (key a) = a) ∧
    ∀ a ∈ List.finRange n, way a ≠ .unkeyed

/-- The check, decided by plain loops (fast on long lists). -/
instance (key : Fin n → String) (way : Fin n → Way) (zones : Array (Array (Fin n)))
    (rep : Nat → String → Fin n) : Decidable (Check key way zones rep) :=
  decidable_of_iff ((List.range zones.size).all (fun z =>
      (zones.getD z #[]).toList.all fun a => rep z (key a) == a) = true ∧
      (List.finRange n).all (fun a => way a != .unkeyed) = true)
    (by simp only [Check, List.all_eq_true, Array.mem_toList_iff, beq_iff_eq, bne_iff_ne,
      ne_eq])

end Englib.MixUps
