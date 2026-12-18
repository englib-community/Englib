/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance

/-!
# Dose limits of workers and the regulations that set them: definitions

The definitions of `Englib.Resources.Nuclear.DoseLimits` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- Readings of "`n` consecutive months". -/
inductive Reading where
  /-- Whole calendar months. -/
  | calendarMonths
  /-- From any day to the same day of the month, `n` months later. -/
  | anyDay
  deriving DecidableEq, Repr

/-- Months that certainly contain such a period. -/
def Reading.span (n : Nat) : Reading → Nat
  | calendarMonths => n
  | anyDay => n + 1

/-- Limits over consecutive months, in mSv. -/
structure DoseLimits where
  /-- Whole body, effective dose. -/
  wholeBody : Rat
  /-- Extremities, and any 1 cm² of skin (mean), equivalent dose. -/
  skinExtremities : Rat
  /-- Lens of the eye, equivalent dose. -/
  lens : Rat

/-- Age groups. -/
inductive AgeGroup where
  /-- Eighteen or more. -/
  | adult
  /-- At least sixteen and under eighteen. -/
  | young
  deriving DecidableEq, Repr

variable {Area : Type}

/-- Limits, with their text and the workers they cover. -/
structure LimitClause where
  /-- Where the limits are written. -/
  ref : RuleRef
  /-- Age group covered; `none` for every worker. -/
  group : Option AgeGroup
  /-- The limits. -/
  limits : DoseLimits

/-- The clause covers workers of group `g`. -/
def LimitClause.Covers (c : LimitClause) (g : AgeGroup) : Prop := ∀ x ∈ c.group, x = g

instance (c : LimitClause) (g : AgeGroup) : Decidable (c.Covers g) := by
  unfold LimitClause.Covers; infer_instance

/-- Protection of the unborn child: a limit, and a duty to stay low. -/
structure UnbornClause where
  /-- Where the limit is written. -/
  limitRef : RuleRef
  /-- Where the duty is written. -/
  dutyRef : RuleRef
  /-- Limit (mSv) from the declaration of pregnancy to birth. -/
  limit : Rat
  /-- The dose must be below the limit; otherwise it may also equal it. -/
  strict : Bool

/-- The dose `d` respects the limit. -/
def UnbornClause.OK (u : UnbornClause) (d : Rat) : Prop :=
  if u.strict then d < u.limit else d ≤ u.limit

instance (u : UnbornClause) (d : Rat) : Decidable (u.OK d) := by
  unfold UnbornClause.OK; infer_instance

/-- A national regulation of worker doses. -/
structure DoseRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Length of the period of the limits, in months. -/
  months : Nat
  /-- Limits. -/
  limits : List LimitClause
  /-- Unborn child, if regulated. -/
  unborn : Option UnbornClause

/-- An article of the French labour code. -/
def labourCode (article edition : String) : RuleRef where
  issuer := "République française"
  identifier := "Code du travail"
  edition := "version shown as of " ++ edition
  clause := article
  jurisdiction := .country .france
  force := .binding

/-- Regulations transcribed so far. France: R. 4451-6 speaks of any worker,
young ones included; R. 4451-8 of those at least sixteen and under eighteen. -/
def doseRegulations : List DoseRegulation := [
  { country := .france
    name := "code-travail-dose-v1"
    months := 12
    limits := [
      ⟨labourCode "R. 4451-6" "2018-07-01", none, ⟨20, 500, 20⟩⟩,
      ⟨labourCode "R. 4451-8" "2021-08-21", some .young, ⟨6, 150, 15⟩⟩]
    unborn := some ⟨labourCode "R. 4451-7, limit" "2018-07-01",
      labourCode "R. 4451-7, as low as reasonably possible" "2018-07-01", 1, true⟩ }]

/-- The regulation of a country with this name. -/
def DoseRegulation.find? (country name : String) : Option DoseRegulation :=
  doseRegulations.find? fun R => R.country.code == country && R.name == name

/-- The duty that Lean cannot check. -/
def DoseRegulation.evidence (R : DoseRegulation) : List RuleRef :=
  R.unborn.toList.map UnbornClause.dutyRef

/-- Month `k` of a list of monthly totals; zero after its end. -/
def monthly (l : List Rat) (k : Nat) : Rat := l.getD k 0

/-- Monthly totals of a worker (mSv); `skin` is for the most exposed surface. -/
structure Totals where
  /-- Effective dose. -/
  wholeBody : List Rat
  /-- Equivalent dose of the most exposed 1 cm² of skin. -/
  skin : List Rat
  /-- Equivalent dose of the extremities. -/
  extremities : List Rat
  /-- Equivalent dose of the lens of the eye. -/
  lens : List Rat
  deriving Repr

end Nuclear

end Englib

namespace Englib

namespace Nuclear

variable {Area : Type}

/-- Every `span` consecutive months of the list are within the limit.
Over `Rat`, the model's `MonthsOK` (`MonthsOKQ_eq`). -/
def MonthsOKQ (n : Nat) (r : Reading) (limit : Rat) (l : List Rat) : Prop :=
  0 ≤ limit ∧
    ∀ k < l.length, (List.ofFn fun (j : Fin (r.span n)) => (fun j : Nat => monthly l
        (k + j)) j).sum ≤ limit

instance (n : Nat) (r : Reading) (limit : Rat) (l : List Rat) : Decidable
    (MonthsOKQ n r limit l) := by
  unfold MonthsOKQ; infer_instance

/-- The totals are within the limits. Over `Rat`, the model's `Within` (`WithinQ_eq`). -/
def Totals.WithinQ (T : Totals) (n : Nat) (r : Reading) (L : DoseLimits) : Prop :=
  MonthsOKQ n r L.wholeBody T.wholeBody ∧ MonthsOKQ n r L.skinExtremities T.skin ∧
  MonthsOKQ n r L.skinExtremities T.extremities ∧ MonthsOKQ n r L.lens T.lens

instance (T : Totals) (n : Nat) (r : Reading) (L : DoseLimits) : Decidable (T.WithinQ n r L) := by
  unfold Totals.WithinQ; infer_instance

/-- `∀ d ∈ o, p d` for an optional value `o` (true when there is none), decided. -/
instance decidableForallMemOption {α : Type} (o : Option α) (p : α → Prop) [DecidablePred p] :
    Decidable (∀ d ∈ o, p d) :=
  match o with
  | none => isTrue fun _ h => nomatch h
  | some a =>
    if h : p a then isTrue fun _ hd => Option.some.inj hd ▸ h
    else isFalse fun H => h (H a rfl)

/-- **Exact check** of monthly totals against a regulation. Over `Rat`, the model's
`Totals.Check` (`Totals.CheckQ_eq`); written by hand. -/
def Totals.CheckQ (T : Totals) (R : DoseRegulation) (r : Reading) (g : AgeGroup)
    (unborn : Option Rat) : Prop :=
  (∀ c ∈ R.limits, c.Covers g → T.WithinQ R.months r c.limits) ∧
  ∀ u ∈ R.unborn, ∀ d ∈ unborn, u.OK d

instance (T : Totals) (R : DoseRegulation) (r : Reading) (g : AgeGroup) (u : Option Rat) :
    Decidable (T.CheckQ R r g u) := by
  unfold Totals.CheckQ; infer_instance

end Nuclear

end Englib
