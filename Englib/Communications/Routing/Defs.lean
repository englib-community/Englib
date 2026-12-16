/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Shortest routes: definitions

The definitions of `Englib.Communications.Routing` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400604`
-/

@[expose] public section

namespace Englib

namespace Routing

/-- One-way links `(from, to, length)`. -/
structure Network where
  /-- The links. -/
  links : List (Nat × Nat × Rat)

namespace Network

variable (g : Network)

/-- A route: links in a row, from one place to another. -/
def IsRoute : List (Nat × Nat × Rat) → Nat → Nat → Prop
  | [], s, t => s = t
  | l :: r, s, t => l ∈ g.links ∧ l.1 = s ∧ IsRoute r l.2.1 t

/-- Decidability of `IsRoute`. -/
def decIsRoute : (r : List (Nat × Nat × Rat)) → (s t : Nat) → Decidable (g.IsRoute r s t)
  | [], s, t => inferInstanceAs (Decidable (s = t))
  | l :: r, _, t =>
    have := decIsRoute r l.2.1 t
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance decidableIsRoute (r : List (Nat × Nat × Rat)) (s t : Nat) : Decidable (g.IsRoute r s t) :=
  g.decIsRoute r s t

/-- Length of a route. -/
def length (r : List (Nat × Nat × Rat)) : Rat := (r.map fun l => l.2.2).sum

/-- Prices: no link is shorter than the difference of the prices of its ends. -/
def Priced (p : Nat → Rat) : Prop := ∀ l ∈ g.links, p l.2.1 - p l.1 ≤ l.2.2

instance decidablePriced (p : Nat → Rat) : Decidable (g.Priced p) := by
  unfold Priced; infer_instance

/-- **Exact check** of a route, with prices as a proof. -/
def Check (r : List (Nat × Nat × Rat)) (s t : Nat) (p : Nat → Rat) : Prop :=
  g.IsRoute r s t ∧ g.Priced p ∧ length r = p t - p s

instance decidableCheck (r : List (Nat × Nat × Rat)) (s t : Nat) (p : Nat → Rat) :
    Decidable (g.Check r s t p) := by
  unfold Check; infer_instance

variable {g}

end Network

end Routing

end Englib
