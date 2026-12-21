/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.SinglePoints.Defs

/-!
# Networks that survive k failures: definitions

The definitions of `Englib.Practice.FailureTolerance` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.FailureTolerance

open SinglePoints

variable {n : Nat}

/-- A route: its parts in order and the index of the link of each step. -/
abbrev Route (n : Nat) := List (Fin n) × List Nat

/-- The route goes from `s` to `t` through links of the network. -/
def Walks (N : Net n) (s t : Fin n) (r : Route n) : Prop :=
  N.stepsOk r.1 r.2 = true ∧ r.1.head? = some s ∧ r.1.getLast? = some t

instance (N : Net n) (s t : Fin n) (r : Route n) : Decidable (Walks N s t r) := by
  unfold Walks; infer_instance

/-- The parts of a route between its ends. -/
def inner (r : Route n) : List (Fin n) := r.1.tail.dropLast

/-- Route `j` of the list (or nothing). -/
def routeAt (routes : List (Route n)) (j : Nat) : Route n := routes.getD j ([], [])

/-- Every link belongs to at most one route: `owner i` is the route of every use of link `i`. -/
def LinkDisjoint (routes : List (Route n)) (owner : Nat → Nat) : Prop :=
  ∀ j ∈ List.range routes.length, ∀ i ∈ (routeAt routes j).2, owner i = j

/-- Decided route by route, link by link (linear in the routes' length). -/
instance (routes : List (Route n)) (owner : Nat → Nat) :
    Decidable (LinkDisjoint routes owner) :=
  @List.decidableBAll _ _ (fun j => List.decidableBAll _ (routeAt routes j).2) _

/-- Every part between the ends belongs to at most one route. -/
def PartDisjoint (routes : List (Route n)) (owner : Fin n → Nat) : Prop :=
  ∀ j ∈ List.range routes.length, ∀ x ∈ inner (routeAt routes j), owner x = j

/-- Decided route by route, part by part (linear in the routes' length, not in the number of
parts of the network). -/
instance (routes : List (Route n)) (owner : Fin n → Nat) :
    Decidable (PartDisjoint routes owner) :=
  @List.decidableBAll _ _ (fun j => List.decidableBAll _ (inner (routeAt routes j))) _

/-- Removing the links of `cut` separates `t` from `s`: `side` holds at `s`, not at `t`, and
every other link joins two parts on the same side. -/
def LinkCut (N : Net n) (s t : Fin n) (cut : List Nat) (side : Fin n → Bool) : Prop :=
  side s = true ∧ side t = false ∧
    ∀ i ∈ List.range N.links.size, i ∉ cut → ∀ e ∈ N.links[i]?, side e.1 = side e.2

instance (N : Net n) (s t : Fin n) (cut : List Nat) (side : Fin n → Bool) :
    Decidable (LinkCut N s t cut side) := by
  unfold LinkCut; infer_instance

/-- Removing the parts of `cut` (not `s`, not `t`) separates `t` from `s`. -/
def PartCut (N : Net n) (s t : Fin n) (cut : List (Fin n)) (side : Fin n → Bool) : Prop :=
  side s = true ∧ side t = false ∧ s ∉ cut ∧ t ∉ cut ∧
    ∀ i ∈ List.range N.links.size, ∀ e ∈ N.links[i]?,
      e.1 ∉ cut → e.2 ∉ cut → side e.1 = side e.2

instance (N : Net n) (s t : Fin n) (cut : List (Fin n)) (side : Fin n → Bool) :
    Decidable (PartCut N s t cut side) := by
  unfold PartCut; infer_instance

end Englib.FailureTolerance
