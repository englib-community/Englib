/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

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

/-- Severity, occurrence and detection ratings of a failure mode. -/
structure Ratings where
  /-- How bad the effect is. -/
  severity : ℕ
  /-- How likely the failure is. -/
  occurrence : ℕ
  /-- How hard it is to detect in time (high = hard). -/
  detection : ℕ
  deriving DecidableEq, Repr

/-- The risk priority number: severity × occurrence × detection. -/
def Ratings.rpn (r : Ratings) : ℕ := r.severity * r.occurrence * r.detection

/-- An FMEA table: `n` parts, `m` failure modes, the scale and the levels that call for action. -/
structure Table (n m : ℕ) where
  /-- The part of each mode. -/
  part : Fin m → Fin n
  /-- The ratings of each mode. -/
  ratings : Fin m → Ratings
  /-- Whether each mode has an action. -/
  action : Fin m → Bool
  /-- The ratings expected after the action, if given. -/
  after : Fin m → Option Ratings
  /-- The top of the rating scale (ratings go from 1 to it). -/
  scale : ℕ
  /-- A severity at or above this needs an action. -/
  severityLevel : ℕ
  /-- A risk priority number at or above this needs an action. -/
  rpnLevel : ℕ

namespace Table

variable {n m : ℕ} (t : Table n m)

/-- Ratings on the scale: each from 1 to `scale`. -/
def OnScale (r : Ratings) : Prop :=
  1 ≤ r.severity ∧ r.severity ≤ t.scale ∧ 1 ≤ r.occurrence ∧ r.occurrence ≤ t.scale ∧
    1 ≤ r.detection ∧ r.detection ≤ t.scale

instance (r : Ratings) : Decidable (t.OnScale r) := by unfold OnScale; infer_instance

/-- Ratings that call for an action: severity or risk priority number at or above its level. -/
def NeedsAction (r : Ratings) : Prop := t.severityLevel ≤ r.severity ∨ t.rpnLevel ≤ r.rpn

instance (r : Ratings) : Decidable (t.NeedsAction r) := by unfold NeedsAction; infer_instance

/-- The check of one mode. -/
def ModeOk (k : Fin m) : Prop :=
  t.OnScale (t.ratings k) ∧ (t.NeedsAction (t.ratings k) → t.action k = true) ∧
    ∀ r, t.after k = some r → t.action k = true ∧ t.OnScale r ∧ r.rpn < t.rpnLevel

instance (k : Fin m) : Decidable (t.ModeOk k) := by
  unfold ModeOk
  cases t.after k <;> simp only [reduceCtorEq, false_implies, implies_true, and_true,
    Option.some.injEq, forall_eq'] <;> infer_instance

/-- **Exact check.** Every part has a mode, and every mode is right. -/
def Check : Prop := (∀ p, ∃ k, t.part k = p) ∧ ∀ k, t.ModeOk k

/-! ### The check in one pass -/

/-- Marks the part of each mode of `l`. -/
def markParts (l : List (Fin m)) (acc : Array Bool) : Array Bool :=
  l.foldl (fun acc k => acc.set! (t.part k) true) acc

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

/-- Which parts have a mode, in one pass. -/
def covered : Array Bool := t.markParts (List.finRange m) (Array.replicate n false)

theorem covered_getD (p : Fin n) : t.covered.getD p false = true ↔ ∃ k, t.part k = p := by
  rw [covered, getD_markParts _ _ _ (by simp)]
  simp [Array.getD_eq_getD_getElem?]

/-- **The check in one pass.** -/
def check : Bool :=
  let c := t.covered
  (List.finRange n).all (c.getD · false) && (List.finRange m).all (decide <| t.ModeOk ·)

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
