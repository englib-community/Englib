/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Trace matrix: definitions

The definitions of `Englib.Practice.TraceMatrix` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401003`
-/

@[expose] public section

namespace Englib.Trace

/-- A trace matrix: `n` items, each at one of `levels` levels of a life cycle (system
requirements, high-level requirements, design, code, tests, ...), and the links between them. -/
structure Matrix (n : Nat) where
  /-- The number of levels. -/
  levels : Nat
  /-- The level of each item, counted from 0 (the top). -/
  level : Fin n → Nat
  /-- Whether the item is a derived one: it has no parent, and says so. -/
  derived : Fin n → Bool
  /-- Whether the item is waived from tracing down, with a reason given in the certificate. -/
  waived : Fin n → Bool
  /-- The links, each from an item to the item of the next level that implements or verifies it. -/
  links : List (Fin n × Fin n)

/-- Marks the item that `f` picks from each link. -/
def mark {n : Nat} (f : Fin n × Fin n → Fin n) (l : List (Fin n × Fin n)) (acc : Array Bool) :
    Array Bool :=
  l.foldl (fun acc x => acc.set! (f x) true) acc

namespace Matrix

variable {n : Nat} (t : Matrix n)

/-- A link goes from an item to one of the next level. -/
def Adjacent (l : Fin n × Fin n) : Prop := t.level l.2 = t.level l.1 + 1

instance (l : Fin n × Fin n) : Decidable (t.Adjacent l) := by unfold Adjacent; infer_instance

/-- The item has a link going down from it. -/
def HasDown (p : Fin n) : Prop := ∃ l ∈ t.links, l.1 = p

/-- The item has a link coming up to it. -/
def HasUp (p : Fin n) : Prop := ∃ l ∈ t.links, l.2 = p

/-- **Exact check.** Every item is at a level; every link joins neighbouring levels; every item
that is not at the last level, and not waived, has a link down; every item that is not at the
first level, and not derived, has a link up. -/
def Check : Prop :=
  (∀ p, t.level p < t.levels) ∧ (∀ l ∈ t.links, t.Adjacent l) ∧
  (∀ p, t.level p + 1 < t.levels → t.waived p = true ∨ t.HasDown p) ∧
  (∀ p, 0 < t.level p → t.derived p = true ∨ t.HasUp p)

/-- **The check in one pass** over the links, and one over the items. -/
def check : Bool :=
  let down := mark (·.1) t.links (Array.replicate n false)
  let up := mark (·.2) t.links (Array.replicate n false)
  (List.finRange n).all (fun p => decide (t.level p < t.levels)) &&
  t.links.all (fun l => decide (t.Adjacent l)) &&
  (List.finRange n).all (fun p =>
    !decide (t.level p + 1 < t.levels) || t.waived p || down.getD p false) &&
  (List.finRange n).all (fun p => !decide (0 < t.level p) || t.derived p || up.getD p false)

end Matrix

end Englib.Trace
