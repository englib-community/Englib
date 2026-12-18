/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Assembly order, and what must come off to reach a part: definitions

The definitions of `Englib.Practice.Assembly` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Assembly

/-- `n` parts and the links between them. -/
structure Plan (n : Nat) where
  /-- Link `(a, b)`: part `b` is in the way of part `a`. So `a` goes in before `b`, and `b`
  comes off before `a`. -/
  blocks : Array (Fin n × Fin n)

namespace Plan

variable {n : Nat} (P : Plan n)

/-- **An assembly order**: `pos i` is the step at which part `i` goes in, and `ord` lists the
part at each step. Each part's step leads back to it, and every part goes in before the parts in
its way. -/
def OrderOk (pos ord : Fin n → Fin n) : Prop :=
  (∀ i, ord (pos i) = i) ∧ ∀ e ∈ P.blocks.toList, pos e.1 < pos e.2

/-- The check, decided by plain loops (fast on large plans). -/
instance (pos ord : Fin n → Fin n) : Decidable (P.OrderOk pos ord) :=
  decidable_of_iff (((List.finRange n).all fun i => ord (pos i) == i) = true ∧
      (P.blocks.toList.all fun e => decide (pos e.1 < pos e.2)) = true)
    (by simp only [OrderOk, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies,
      decide_eq_true_eq])

variable {P}

variable (P)

/-- **The parts that must come off to reach `t`**: `t` itself, and every part in the way of one
that must come off. -/
inductive MustGo (t : Fin n) : Fin n → Prop
  /-- The target. -/
  | self : MustGo t t
  /-- A part in the way of one that must come off. -/
  | blocker {a b : Fin n} : MustGo t a → (a, b) ∈ P.blocks.toList → MustGo t b

/-- A list of parts (as a flag per part) that holds the target and, with each part, every part
in its way. -/
def Closed (S : Fin n → Bool) (t : Fin n) : Prop :=
  S t = true ∧ ∀ e ∈ P.blocks.toList, S e.1 = true → S e.2 = true

/-- The check, decided by a plain loop over the links (fast on large plans). -/
instance (S : Fin n → Bool) (t : Fin n) : Decidable (P.Closed S t) :=
  decidable_of_iff (S t = true ∧ (P.blocks.toList.all fun e => !S e.1 || S e.2) = true)
    (by simp only [Closed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Decidable.imp_iff_not_or, Bool.not_eq_true])

/-- Each part of the list other than the target has a link `edge i` from an earlier part of the
list (`rank` says which is earlier). -/
def Found (S : Fin n → Bool) (t : Fin n) (rank : Fin n → Nat) (edge : Fin n → Nat) : Prop :=
  ∀ i, S i = true → i = t ∨
    ∃ ab ∈ P.blocks[edge i]?, ab.2 = i ∧ S ab.1 = true ∧ rank ab.1 < rank i

/-- `Found` as a plain loop, fast on large plans. -/
def foundB (S : Fin n → Bool) (t : Fin n) (rank : Fin n → Nat) (edge : Fin n → Nat) : Bool :=
  (List.finRange n).all fun i => !S i || i == t ||
    (P.blocks[edge i]?).any fun ab => ab.2 == i && S ab.1 && decide (rank ab.1 < rank i)

variable {P}

end Plan

end Englib.Assembly

