/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Failure modes and effects (FMEA): definitions

The definitions of `Englib.Practice.FMEA` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.FMEA

/-- Severity, occurrence and detection ratings of a failure mode. -/
structure Ratings where
  /-- How bad the effect is. -/
  severity : Nat
  /-- How likely the failure is. -/
  occurrence : Nat
  /-- How hard it is to detect in time (high = hard). -/
  detection : Nat
  deriving DecidableEq, Repr

/-- The risk priority number: severity × occurrence × detection. -/
def Ratings.rpn (r : Ratings) : Nat := r.severity * r.occurrence * r.detection

/-- An FMEA table: `n` parts, `m` failure modes, the scale and the levels that call for action. -/
structure Table (n m : Nat) where
  /-- The part of each mode. -/
  part : Fin m → Fin n
  /-- The ratings of each mode. -/
  ratings : Fin m → Ratings
  /-- Whether each mode has an action. -/
  action : Fin m → Bool
  /-- The ratings expected after the action, if given. -/
  after : Fin m → Option Ratings
  /-- The top of the rating scale (ratings go from 1 to it). -/
  scale : Nat
  /-- A severity at or above this needs an action. -/
  severityLevel : Nat
  /-- A risk priority number at or above this needs an action. -/
  rpnLevel : Nat

namespace Table

variable {n m : Nat} (t : Table n m)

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

/-- Marks the part of each mode of `l`. -/
def markParts (l : List (Fin m)) (acc : Array Bool) : Array Bool :=
  l.foldl (fun acc k => acc.set! (t.part k) true) acc

/-- Which parts have a mode, in one pass. -/
def covered : Array Bool := t.markParts (List.finRange m) (Array.replicate n false)

/-- **The check in one pass.** -/
def check : Bool :=
  let c := t.covered
  (List.finRange n).all (c.getD · false) && (List.finRange m).all (decide <| t.ModeOk ·)

variable {t}

end Table

end Englib.FMEA

