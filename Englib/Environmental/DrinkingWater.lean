/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-!
# Parametric values of drinking water

A regulation of drinking water sets parametric values: the most of a substance a litre may
contain. Some depend on the date (a value tightened after a transition) or on where the sample is
taken, and some combine two substances. The rule is generic; a regulation enters as data, found
by jurisdiction and name. Concentrations are in mg/L.

## Main definitions

* `DrinkingWater.Parameter`, `DrinkingWater.Sample`: a sample with its date, its place and the
  concentrations measured.
* `DrinkingWater.Clause`: a parametric value in force between two dates, the combined nitrate and
  nitrite condition, or a value at the outlet of a treatment works.
* `DrinkingWater.Regulation`, `DrinkingWater.Regulation.rule`, `DrinkingWater.Regulation.Check`;
  `DrinkingWater.regulations`: the texts transcribed.

## Main statements

* `DrinkingWater.Regulation.complies`: **the check gives compliance** with every clause that
  applies to the sample.
* `DrinkingWater.nitrate_nitrite_bound`: under the combined condition, nitrate is at most its
  parametric value whatever the nitrite.

## Implementation notes

European Union: Directive (EU) 2020/2184 of 16 December 2020 on the quality of water intended for
human consumption, Annex I, Part B, in our own words. Source read: the English text published by
the Publications Office of the EU (CELEX 32020L2184), on 14 December 2026. Transcribed: nitrate
(50 mg/L), nitrite (0.50 mg/L; 0.10 mg/L ex water treatment works), the condition
`[nitrate]/50 + [nitrite]/3 ≤ 1`, arsenic (10 µg/L), antimony (10 µg/L), benzene (1.0 µg/L) and
lead (10 µg/L until 12 January 2036, then 5 µg/L; the text says 5 µg/L "shall be met, at the
latest, by" that date, read here as: from that date).

Dates are numbers `yyyymmdd`. Not covered: the other parameters, the points where compliance is
assessed (Article 6), the sampling and analysis rules (Annexes II and III), derogations
(Article 15), remedial action, and Member States' own stricter values. A parameter not measured
is not checked. Not reviewed by a lawyer or a water quality expert.

## Tags

drinking water, parametric value, nitrate, lead, regulation, compliance

## Summary

- Contents: parametric values of drinking water, jurisdiction as data; EU: Directive (EU)
  2020/2184, Annex I, Part B (nitrate, nitrite, arsenic, antimony, benzene, lead)
- Results: compliance of a sample with every clause that applies; the combined nitrate and
  nitrite condition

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
  date : ℕ
  /-- Taken ex water treatment works. -/
  exWorks : Bool
  /-- Concentrations measured, mg/L. -/
  conc : List (Parameter × ℚ)

/-- The concentration measured for `p`, if any. -/
def Sample.get (s : Sample) (p : Parameter) : Option ℚ := s.conc.lookup p

/-- A clause of a regulation. -/
inductive Clause where
  /-- At most `value` mg/L of `p`, for samples dated from `since` and before `before` (if any). -/
  | value (ref : RuleRef) (p : Parameter) (value : ℚ) (since : ℕ) (before : Option ℕ)
  /-- `[nitrate]/n + [nitrite]/m ≤ 1`, when both are measured. -/
  | combined (ref : RuleRef) (n m : ℚ)
  /-- At most `value` mg/L of `p` in samples taken ex water treatment works. -/
  | exWorks (ref : RuleRef) (p : Parameter) (value : ℚ)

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

/-- **The check gives compliance** with every clause that applies to the sample. -/
theorem Regulation.complies {R : Regulation} {s : Sample} (h : R.Check s) : R.rule.Complies s := by
  intro r hr
  simp only [Regulation.rule, List.mem_map] at hr
  obtain ⟨c, hc, rfl⟩ := hr
  exact h c hc

/-- Under the combined condition, nitrate is at most `n` whatever the (non-negative) nitrite. -/
theorem nitrate_nitrite_bound {x y n m : ℚ} (hn : 0 < n) (hm : 0 < m) (hy : 0 ≤ y)
    (h : x / n + y / m ≤ 1) : x ≤ n := by
  have : 0 ≤ y / m := div_nonneg hy hm.le
  have hx : x / n ≤ 1 := by linarith
  rwa [div_le_one hn] at hx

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
