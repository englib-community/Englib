/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.Fintype.Basic

/-!
# Assembly order, and what must come off to reach a part

Some parts are in the way of others: a cover is in the way of the pump under it. So the pump
must go in before the cover, and the cover must come off before the pump.

Given which part is in the way of which, this module checks:
* an *assembly order*: every part goes in before the parts that are in its way;
* for maintenance, the parts that must come off to reach a given part: enough to free it
  (every part in the way of one of them is in the list too), and all needed (each is in the
  way through a chain of parts).

## Main definitions

* `Assembly.Plan`: the parts and which is in the way of which.
* `Assembly.Plan.OrderOk`: a position for each part, all different, respecting every link.
* `Assembly.Plan.MustGo`: the parts that must come off to reach a target.
* `Assembly.Plan.Closed`, `Assembly.Plan.Found`: what the checker checks for a removal list.

## Main statements

* `Assembly.Plan.OrderOk.injective`, `Assembly.Plan.OrderOk.before`: **the order puts each
  part in once, and every part before the parts in its way.**
* `Assembly.Plan.mustGo_mem`: **a closed list holds every part that must come off.**
* `Assembly.Plan.found_mustGo`: **each part of a found list must come off.**

## Implementation notes

Only the order of parts is modelled: not the room to move a part in or out, nor tools.

## Tags

assembly, disassembly, maintenance, precedence, topological order

## Summary

- Contents: assembly order; what must come off to reach a part
- Results: **every part goes in before the parts in its way**; the removal list is exact

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Assembly

/-- `n` parts and the links between them. -/
structure Plan (n : ℕ) where
  /-- Link `(a, b)`: part `b` is in the way of part `a`. So `a` goes in before `b`, and `b`
  comes off before `a`. -/
  blocks : Array (Fin n × Fin n)

namespace Plan

variable {n : ℕ} (P : Plan n)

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

/-- **Two parts never share a step.** -/
theorem OrderOk.injective {pos ord : Fin n → Fin n} (h : P.OrderOk pos ord) :
    Function.Injective pos := fun i j hij => by
  rw [← h.1 i, ← h.1 j, hij]

/-- **Every part goes in before the parts in its way.** -/
theorem OrderOk.before {pos ord : Fin n → Fin n} (h : P.OrderOk pos ord) {a b : Fin n}
    (hab : (a, b) ∈ P.blocks.toList) : pos a < pos b :=
  h.2 _ hab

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
      imp_iff_not_or, Bool.not_eq_true])

/-- Each part of the list other than the target has a link `edge i` from an earlier part of the
list (`rank` says which is earlier). -/
def Found (S : Fin n → Bool) (t : Fin n) (rank : Fin n → ℕ) (edge : Fin n → ℕ) : Prop :=
  ∀ i, S i = true → i = t ∨
    ∃ ab ∈ P.blocks[edge i]?, ab.2 = i ∧ S ab.1 = true ∧ rank ab.1 < rank i

/-- `Found` as a plain loop, fast on large plans. -/
def foundB (S : Fin n → Bool) (t : Fin n) (rank : Fin n → ℕ) (edge : Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i => !S i || i == t ||
    (P.blocks[edge i]?).any fun ab => ab.2 == i && S ab.1 && decide (rank ab.1 < rank i)

/-- **The loop is sound**: when it says yes, `Found` holds. -/
theorem found_of_foundB {S : Fin n → Bool} {t : Fin n} {rank : Fin n → ℕ} {edge : Fin n → ℕ}
    (h : P.foundB S t rank edge = true) : P.Found S t rank edge := by
  intro i hi
  have := List.all_eq_true.1 h i (List.mem_finRange i)
  simp only [hi, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with rfl | h'
  · exact Or.inl rfl
  · right
    cases he : P.blocks[edge i]? with
    | none => rw [he] at h'; simp at h'
    | some ab =>
      rw [he] at h'
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
      exact ⟨ab, rfl, h'.1.1, h'.1.2, h'.2⟩

variable {P}

/-- **A closed list holds every part that must come off**: removing its parts (latest first)
frees the target. -/
theorem mustGo_mem {S : Fin n → Bool} {t i : Fin n} (hS : P.Closed S t) (h : P.MustGo t i) :
    S i = true := by
  induction h with
  | self => exact hS.1
  | blocker _ hab ih => exact hS.2 _ hab ih

/-- **Each part of a found list must come off.** -/
theorem found_mustGo {S : Fin n → Bool} {t : Fin n} {rank : Fin n → ℕ} {edge : Fin n → ℕ}
    (hF : P.Found S t rank edge) : ∀ (k : ℕ) (i : Fin n), rank i ≤ k → S i = true →
      P.MustGo t i := by
  intro k
  induction k with
  | zero =>
    intro i hr hi
    rcases hF i hi with rfl | ⟨ab, -, -, -, hlt⟩
    · exact .self
    · omega
  | succ k ih =>
    intro i hr hi
    rcases hF i hi with rfl | ⟨ab, he, hb, ha, hlt⟩
    · exact .self
    · have hmem : (ab.1, i) ∈ P.blocks.toList := by
        rw [← hb]
        exact Array.mem_toList_iff.2 (Array.mem_of_getElem? he)
      exact .blocker (ih ab.1 (by omega) ha) hmem

end Plan

end Englib.Assembly
