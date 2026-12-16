/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.Assembly.Defs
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

namespace Plan

variable {n : ℕ} (P : Plan n)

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

/-- The check, decided by a plain loop over the links (fast on large plans). -/
instance (S : Fin n → Bool) (t : Fin n) : Decidable (P.Closed S t) :=
  decidable_of_iff (S t = true ∧ (P.blocks.toList.all fun e => !S e.1 || S e.2) = true)
    (by simp only [Closed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      imp_iff_not_or, Bool.not_eq_true])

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
