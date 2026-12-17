/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance

/-!
# Parametric values of drinking water: definitions

The definitions of `Englib.Environmental.DrinkingWater` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401199`
-/

@[expose] public section

namespace Englib

namespace DrinkingWater

/-- Parameters transcribed. -/
inductive Parameter where
  /-- Nitrate, as NO₃. -/
  | nitrate
  /-- Nitrite, as NO₂. -/
  | nitrite
  /-- Arsenic. -/
  | arsenic
  /-- Antimony. -/
  | antimony
  /-- Benzene. -/
  | benzene
  /-- Lead. -/
  | lead
  deriving DecidableEq, Repr

/-- A sample: its date (`yyyymmdd`), whether it was taken at the outlet of a water treatment
works, and the concentrations measured (mg/L). -/
structure Sample where
  /-- Date, `yyyymmdd`. -/
  date : Nat
  /-- Taken ex water treatment works. -/
  exWorks : Bool
  /-- Concentrations measured, mg/L. -/
  conc : List (Parameter × Rat)

/-- The concentration measured for `p`, if any. -/
def Sample.get (s : Sample) (p : Parameter) : Option Rat := s.conc.lookup p

/-- A clause of a regulation. -/
inductive Clause where
  /-- At most `value` mg/L of `p`, for samples dated from `since` and before `before` (if any). -/
  | value (ref : RuleRef) (p : Parameter) (value : Rat) (since : Nat) (before : Option Nat)
  /-- `[nitrate]/n + [nitrite]/m ≤ 1`, when both are measured. -/
  | combined (ref : RuleRef) (n m : Rat)
  /-- At most `value` mg/L of `p` in samples taken ex water treatment works. -/
  | exWorks (ref : RuleRef) (p : Parameter) (value : Rat)

/-- Where the clause is written. -/
def Clause.ref : Clause → RuleRef
  | .value r .. => r
  | .combined r .. => r
  | .exWorks r .. => r

/-- The clause covers the sample. -/
def Clause.Applies (c : Clause) (s : Sample) : Prop :=
  match c with
  | .value _ p _ since before =>
      (s.get p).isSome ∧ since ≤ s.date ∧ ∀ b ∈ before, s.date < b
  | .combined .. => (s.get .nitrate).isSome ∧ (s.get .nitrite).isSome
  | .exWorks _ p _ => s.exWorks = true ∧ (s.get p).isSome

/-- The sample meets the clause. -/
def Clause.Holds (c : Clause) (s : Sample) : Prop :=
  match c with
  | .value _ p v _ _ => ∀ x ∈ s.get p, x ≤ v
  | .combined _ n m => ∀ x ∈ s.get .nitrate, ∀ y ∈ s.get .nitrite, x / n + y / m ≤ 1
  | .exWorks _ p v => ∀ x ∈ s.get p, x ≤ v

instance (c : Clause) (s : Sample) : Decidable (c.Applies s) := by
  cases c <;> unfold Clause.Applies <;> infer_instance

instance (c : Clause) (s : Sample) : Decidable (c.Holds s) := by
  cases c <;> unfold Clause.Holds <;> infer_instance

/-- A regulation of drinking water. -/
structure Regulation where
  /-- Where it has force. -/
  jurisdiction : Jurisdiction
  /-- Name and version of the transcription. -/
  name : String
  /-- Its clauses. -/
  clauses : List Clause

/-- The regulation as a `Rule` on samples. -/
def Regulation.rule (R : Regulation) : Rule Sample :=
  ⟨R.clauses.map fun c => ⟨c.ref, c.Applies, c.Holds⟩⟩

/-- The check: every clause that covers the sample holds. -/
def Regulation.Check (R : Regulation) (s : Sample) : Prop :=
  ∀ c ∈ R.clauses, c.Applies s → c.Holds s

instance (R : Regulation) (s : Sample) : Decidable (R.Check s) := by
  unfold Regulation.Check; infer_instance

/-- Directive (EU) 2020/2184, Annex I, Part B. -/
def eu2184 (clause : String) : RuleRef where
  issuer := "European Parliament and Council of the European Union"
  identifier := "Directive (EU) 2020/2184"
  edition := "of 16 December 2020"
  clause := "Annex I, Part B, " ++ clause
  jurisdiction := .europeanUnion
  force := .binding

/-- Regulations transcribed so far (mg/L). -/
def regulations : List Regulation := [
  { jurisdiction := .europeanUnion
    name := "eu-2020-2184"
    clauses := [
      .value (eu2184 "Nitrate") .nitrate 50 0 none,
      .value (eu2184 "Nitrite") .nitrite (1 / 2) 0 none,
      .combined (eu2184 "Nitrate and Nitrite, notes") 50 3,
      .exWorks (eu2184 "Nitrite, notes (ex water treatment works)") .nitrite (1 / 10),
      .value (eu2184 "Arsenic") .arsenic (1 / 100) 0 none,
      .value (eu2184 "Antimony") .antimony (1 / 100) 0 none,
      .value (eu2184 "Benzene") .benzene (1 / 1000) 0 none,
      .value (eu2184 "Lead, notes (until 12 January 2036)") .lead (1 / 100) 0 (some 20360112),
      .value (eu2184 "Lead") .lead (1 / 200) 20360112 none] }]

/-- The regulation of that jurisdiction with that name, if transcribed. -/
def find? (j : Jurisdiction) (name : String) : Option Regulation :=
  regulations.find? fun R => R.jurisdiction = j ∧ R.name = name

end DrinkingWater

end Englib
