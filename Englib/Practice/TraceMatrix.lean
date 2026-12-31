/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.TraceMatrix.Defs
public import Mathlib.Data.Fintype.Basic

/-!
# Trace matrix

A safety process asks that what a system must do be traced through its life cycle: each
system requirement to the requirements below it, to the design, the code and the tests, and each
item back up to what it serves. An item with no parent is allowed only if it is declared
*derived* (and handed to the safety assessment); an item with no way down is allowed only if it is
*waived*, with a reason.

## Main definitions

* `Trace.Matrix n`: items with a level, a derived flag, a waiver flag, and links.
* `Trace.Matrix.Check`: the claim; `Trace.Matrix.check`: the same in one pass (`check_iff`).

## Main statements

* `Trace.Matrix.link_adjacent`: every link joins neighbouring levels.
* `Trace.Matrix.down_of_not_last`: an item that is not at the last level and not waived has a
  link down.
* `Trace.Matrix.up_of_not_first`: an item that is not at the first level and not derived has a
  link up.

## Implementation notes

The check proves the matrix is complete in both directions. It does not prove that a link is
true (that the code implements the requirement, that the test verifies it), that the items
are the right ones, or that a waiver or a derived item is justified: people review those.

## Tags

traceability, requirements, verification, DO-178C, ISO 26262, IEC 61508

## Summary

- Contents: trace matrix of a life cycle
- Results: **every item traces down and up, or is a declared exception**

## Field

ANZSRC 2020 `401003`
-/

@[expose] public section

namespace Englib.Trace

/-! ### The check in one pass -/

theorem getD_mark {n : ℕ} (f : Fin n × Fin n → Fin n) (l : List (Fin n × Fin n)) (acc : Array Bool)
    (h : acc.size = n) (p : Fin n) :
    (mark f l acc).getD p false = (acc.getD p false || l.any (f · = p)) := by
  induction l generalizing acc with
  | nil => simp [mark]
  | cons k l ih =>
    have step := ih
    simp only [mark] at step
    simp only [mark, List.foldl_cons, List.any_cons]
    rw [step _ (by simp [h])]
    by_cases hp : f k = p
    · subst hp
      simp [Array.getD_eq_getD_getElem?, h]
    · have hne : (f k : ℕ) ≠ p := fun e => hp (Fin.ext e)
      simp [Array.getD_eq_getD_getElem?, hne, hp]

namespace Matrix

variable {n : ℕ} (t : Matrix n)

theorem marked_iff (f : Fin n × Fin n → Fin n) (p : Fin n) :
    (mark f t.links (Array.replicate n false)).getD p false = true ↔ ∃ l ∈ t.links, f l = p := by
  rw [getD_mark _ _ _ (by simp)]
  simp [Array.getD_eq_getD_getElem?]

theorem check_iff : t.check = true ↔ t.Check := by
  simp only [check, Check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    HasDown, HasUp, marked_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, fun p hp => ?_, fun p hp => ?_⟩
    · rcases h3 p with (h | h) | h
      · exact absurd hp h
      · exact Or.inl h
      · exact Or.inr h
    · rcases h4 p with (h | h) | h
      · exact absurd hp h
      · exact Or.inl h
      · exact Or.inr h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, h2⟩, fun p => ?_⟩, fun p => ?_⟩
    · by_cases hp : t.level p + 1 < t.levels
      · rcases h3 p hp with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · exact Or.inl (Or.inl hp)
    · by_cases hp : 0 < t.level p
      · rcases h4 p hp with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · exact Or.inl (Or.inl hp)

instance : Decidable t.Check := decidable_of_iff _ t.check_iff

/-! ### What the check proves -/

variable {t}

/-- **Every link joins neighbouring levels.** -/
theorem link_adjacent (h : t.Check) {l : Fin n × Fin n} (hl : l ∈ t.links) : t.Adjacent l :=
  h.2.1 l hl

/-- **An item that is not at the last level, and not waived, has a link down.** -/
theorem down_of_not_last (h : t.Check) {p : Fin n} (hp : t.level p + 1 < t.levels)
    (hw : t.waived p = false) : t.HasDown p := by
  rcases h.2.2.1 p hp with h | h
  · simp [hw] at h
  · exact h

/-- **An item that is not at the first level, and not derived, has a link up.** -/
theorem up_of_not_first (h : t.Check) {p : Fin n} (hp : 0 < t.level p)
    (hd : t.derived p = false) : t.HasUp p := by
  rcases h.2.2.2 p hp with h | h
  · simp [hd] at h
  · exact h

end Matrix

end Englib.Trace
