/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.FMEA.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Basic

/-!
# Failure modes and effects (FMEA)

An FMEA is a table of how each part of a system can fail (a *failure mode*: a pump stops, a
seal leaks), what happens then, and three ratings on a scale such as 1 to 10:

* *severity*: how bad the effect is;
* *occurrence*: how likely the failure is;
* *detection*: how hard it is to see the failure before it does harm (high = hard).

Their product is the *risk priority number* (RPN). A mode whose severity or RPN reaches a set
level needs an *action* (a backup, a sensor, a better part). The levels and the scale come from
the method or standard followed: they are parameters here, never built in.

## Main definitions

* `FMEA.Table n m`: `n` parts and `m` failure modes, each with its part, ratings, whether it has
  an action, and the ratings expected after the action, if given.
* `FMEA.Table.rpn`, `FMEA.Table.NeedsAction`.
* `FMEA.Table.Check`: every part has a mode, ratings are on the scale, every mode that needs
  an action has one, and, where ratings after the action are given, their risk priority number
  is below its level (an action rarely lowers the severity: it makes the failure less likely
  or easier to see).
* `FMEA.Table.check`: the same check in one pass (`check_iff`).

## Main statements

* `FMEA.Table.every_part`: every part has at least one failure mode.
* `FMEA.Table.action_of_needs`: every mode at or above the levels has an action.
* `FMEA.Table.after_ok`: the risk priority number expected after an action is below its level.

## Implementation notes

The check proves the table is complete and consistent with its own rules. It does not prove
that the modes listed are all the ways a part can fail, that the ratings are right, or that an
action works: people judge that.

## Tags

FMEA, FMECA, failure mode, risk priority number, reliability, safety

## Summary

- Contents: failure modes and effects
- Results: **every part has a mode; every serious mode has an action that brings its risk below the
  level**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.FMEA

namespace Table

variable {n m : ℕ} (t : Table n m)

/-! ### The check in one pass -/

theorem getD_markParts (l : List (Fin m)) (acc : Array Bool) (h : acc.size = n) (p : Fin n) :
    (t.markParts l acc).getD p false = (acc.getD p false || l.any (t.part · = p)) := by
  induction l generalizing acc with
  | nil => simp [markParts]
  | cons k l ih =>
    have step := ih
    simp only [markParts] at step
    simp only [markParts, List.foldl_cons, List.any_cons]
    rw [step _ (by simp [h])]
    by_cases hp : t.part k = p
    · subst hp
      simp [Array.getD_eq_getD_getElem?, h]
    · have hne : (t.part k : ℕ) ≠ p := fun e => hp (Fin.ext e)
      simp [Array.getD_eq_getD_getElem?, hne, hp]

theorem covered_getD (p : Fin n) : t.covered.getD p false = true ↔ ∃ k, t.part k = p := by
  rw [covered, getD_markParts _ _ _ (by simp)]
  simp [Array.getD_eq_getD_getElem?]

theorem check_iff : t.check = true ↔ t.Check := by
  simp only [check, Check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq]
  exact and_congr_left' (forall_congr' fun p => t.covered_getD p)

instance : Decidable t.Check := decidable_of_iff _ t.check_iff

/-! ### What the check proves -/

variable {t}

/-- **Every part has at least one failure mode.** -/
theorem every_part (h : t.Check) (p : Fin n) : ∃ k, t.part k = p := h.1 p

/-- **Every mode at or above the levels has an action.** -/
theorem action_of_needs (h : t.Check) {k : Fin m} (hk : t.NeedsAction (t.ratings k)) :
    t.action k = true := (h.2 k).2.1 hk

/-- **The risk priority number expected after an action is below its level.** -/
theorem after_ok (h : t.Check) {k : Fin m} {r : Ratings} (hk : t.after k = some r) :
    r.rpn < t.rpnLevel := ((h.2 k).2.2 r hk).2.2

end Table

end Englib.FMEA
