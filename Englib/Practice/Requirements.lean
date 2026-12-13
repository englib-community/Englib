/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Requirements traced to evidence

A system must meet requirements ("the rover weighs at most 200 kg"). A requirement is either
shown directly, by *evidence* (a passing Englib certificate, a test, an analysis, an inspection
or a demonstration), or split into smaller requirements, each shown in turn. A requirement
that is neither shown nor split is a gap.

## Main definitions

* `Requirements.Tree n`: `n` requirements, each with a parent (or none) and whether it has
  passing evidence.
* `Requirements.Tree.Check`: parents come first, and every requirement has passing evidence
  or is split.
* `Requirements.Tree.check`: the same check in one pass (`check_iff`).
* `Requirements.Tree.Below`: one requirement is the same as, or a part of a part of …, another.

## Main statements

* `Requirements.Tree.reaches_evidence`: **every requirement leads down to passing evidence**:
  itself, or a requirement split from it, has passing evidence.

## Implementation notes

The check proves the tracing is complete. It does not prove that the evidence is right or
that it shows what the requirement means: a test report, an inspection or the wording of a
requirement are for people to judge. Englib certificates used as evidence are checked when
the requirements are.

## Tags

requirements, traceability, verification, evidence, systems engineering

## Summary

- Contents: requirements traced to evidence
- Results: **every requirement leads down to passing evidence**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Requirements

/-- `n` requirements. -/
structure Tree (n : ℕ) where
  /-- The requirement each one is split from, if any. -/
  parent : Fin n → Option (Fin n)
  /-- Whether it has passing evidence of its own. -/
  shown : Fin n → Bool

namespace Tree

variable {n : ℕ} (r : Tree n)

/-- **Exact check.** Parents come first, and each requirement is shown or split. -/
def Check : Prop :=
  ∀ i, (∀ p, r.parent i = some p → p < i) ∧ (r.shown i = true ∨ ∃ j, r.parent j = some i)

/-- `Below r i j`: `j` is `i`, or split from a requirement below `i`. -/
inductive Below : Fin n → Fin n → Prop
  /-- A requirement is below itself. -/
  | refl (i : Fin n) : Below i i
  /-- A part of a requirement below `i` is below `i`. -/
  | step {i j k : Fin n} : Below i j → r.parent k = some j → Below i k

/-! ### The check in one pass -/

/-- Marks the parent of each `j` of `l` as split. -/
def markParents (l : List (Fin n)) (acc : Array Bool) : Array Bool :=
  l.foldl (fun acc j => match r.parent j with
    | some i => acc.set! i true
    | none => acc) acc

theorem getD_markParents (l : List (Fin n)) (acc : Array Bool) (h : acc.size = n)
    (i : Fin n) :
    (r.markParents l acc).getD i false = (acc.getD i false || l.any (r.parent · = some i)) := by
  induction l generalizing acc with
  | nil => simp [markParents]
  | cons j l ih =>
    have step := ih
    simp only [markParents] at step
    simp only [markParents, List.foldl_cons, List.any_cons]
    cases hp : r.parent j with
    | none =>
      simp only [reduceCtorEq, decide_false, Bool.false_or]
      exact step acc h
    | some p =>
      simp only []
      rw [step _ (by simp [h])]
      by_cases hpi : p = i
      · subst hpi
        simp [Array.getD_eq_getD_getElem?, h]
      · have hne : (p : ℕ) ≠ i := fun e => hpi (Fin.ext e)
        simp [Array.getD_eq_getD_getElem?, hne, hpi]

/-- Which requirements are split, in one pass. -/
def splitArr : Array Bool := r.markParents (List.finRange n) (Array.replicate n false)

theorem splitArr_getD (i : Fin n) :
    r.splitArr.getD i false = true ↔ ∃ j, r.parent j = some i := by
  rw [splitArr, getD_markParents _ _ _ (by simp)]
  simp [Array.getD_eq_getD_getElem?]

/-- **The check in one pass.** -/
def check : Bool :=
  let s := r.splitArr
  (List.finRange n).all fun i =>
    (match r.parent i with | some p => decide (p < i) | none => true) &&
      (r.shown i || s.getD i false)

theorem check_iff : r.check = true ↔ r.Check := by
  simp only [check, List.all_eq_true, List.mem_finRange, true_implies, Check,
    Bool.and_eq_true, Bool.or_eq_true, splitArr_getD]
  refine forall_congr' fun i => and_congr_left' ?_
  cases e : r.parent i with
  | none => simp
  | some p => simp

instance : Decidable r.Check := decidable_of_iff _ r.check_iff

/-! ### What the check proves -/

variable {r}

/-- A requirement split from `i` adds a first step to a chain below it. -/
theorem Below.head {i k j : Fin n} (hk : r.parent k = some i) (hb : r.Below k j) :
    r.Below i j := by
  induction hb with
  | refl => exact .step (.refl i) hk
  | step _ hl ih => exact .step ih hl

/-- **Every requirement leads down to passing evidence**: itself or a requirement split from it
(at any depth) has passing evidence. -/
theorem reaches_evidence (h : r.Check) (i : Fin n) : ∃ j, r.Below i j ∧ r.shown j = true := by
  rcases (h i).2 with hs | ⟨k, hk⟩
  · exact ⟨i, .refl i, hs⟩
  · have hlt : i < k := (h k).1 i hk
    obtain ⟨j, hb, hj⟩ := reaches_evidence h k
    exact ⟨j, Below.head hk hb, hj⟩
termination_by n - i.val
decreasing_by have := Fin.lt_def.mp hlt; omega

end Tree

end Englib.Requirements
