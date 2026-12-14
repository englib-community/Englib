/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-!
# Permissible noise exposure of workers

A regulation of occupational noise gives, for each sound level, the time a worker may be exposed
in a day. A day with several levels is combined: the sum of the fractions `C/T` (time spent at a
level over the time permitted at it) must not exceed one. The rule is generic; a regulation enters
as data, found by country (ISO 3166) and name. Levels in dBA (slow response), times in hours.

## Main definitions

* `NoiseExposure.Row`, `NoiseExposure.Regulation`: a table of permitted times and the level below
  which exposure is not counted.
* `NoiseExposure.Regulation.permitted`: the time permitted at a level, from the first row at or
  above it.
* `NoiseExposure.Regulation.dose`: the sum of the fractions for a day.
* `NoiseExposure.Regulation.rule`, `NoiseExposure.Regulation.Check`;
  `NoiseExposure.regulations`: the texts transcribed.

## Main statements

* `NoiseExposure.Regulation.complies`: **the check gives compliance** with the transcribed limit.
* `NoiseExposure.dose_le_of_le`: a shorter day at the same levels never has a larger dose.

## Implementation notes

United States: 29 CFR 1910.95, Occupational noise exposure, Table G-16 and its footnote 1, in our
own words. Source read: osha.gov (standard number 1910.95 and Appendix A), on 14 December 2026;
the page shows the history up to 73 FR 75584, 12 December 2008.

**Two points of the text are read conservatively, so a refusal does not prove a breach.**
Table G-16 lists permitted times at nine levels from 90 to 115 dBA. For a level between two rows
the time of the next row up is used: the table's times are at most those of the formula of
Appendix A, `T = 8 / 2^((L − 90)/5)`, which decreases with the level, so this never permits more
than either. Levels from 80 dBA are counted, at the time of the 90 dBA row when below it, as
paragraph (d)(2)(i) integrates levels from 80 dBA in measurements; below 80 dBA they are not
counted. Levels above 115 dBA, absent from Table G-16, are refused. Not covered: impulsive noise
(140 dB peak), the hearing conservation programme and its action level, engineering controls and
protective equipment (paragraph (b)), and how levels are measured. Not reviewed by a lawyer or an
occupational hygienist.

## Tags

occupational noise, permissible exposure limit, noise dose, regulation, compliance

## Summary

- Contents: permissible noise exposure, country as data; US: 29 CFR 1910.95, Table G-16
- Results: compliance of a day's exposure through the combined dose, read conservatively

## Field

ANZSRC 2020 `401701`
-/

@[expose] public section

namespace Englib

namespace NoiseExposure

/-- A row of a table: at `level` dBA, at most `hours` a day. -/
structure Row where
  /-- Sound level, dBA. -/
  level : ℚ
  /-- Time permitted, hours a day. -/
  hours : ℚ

/-- A period of a day spent at one level. -/
structure Period where
  /-- Sound level, dBA. -/
  level : ℚ
  /-- Time spent, hours. -/
  hours : ℚ

/-- A regulation of occupational noise. -/
structure Regulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Where the table and the combination rule are written. -/
  ref : RuleRef
  /-- Rows, by increasing level. -/
  rows : List Row
  /-- Levels below this are not counted. -/
  floor : ℚ

/-- Time permitted at level `L`: that of the first row at or above `L`; `none` above the table.
Levels below `floor` are not counted (`none` is never returned for them, see `fraction`). -/
def Regulation.permitted (R : Regulation) (L : ℚ) : Option ℚ :=
  (R.rows.find? fun r => decide (L ≤ r.level)).map (·.hours)

/-- Fraction of the day's allowance used by a period, if its level is covered. -/
def Regulation.fraction (R : Regulation) (p : Period) : Option ℚ :=
  if p.level < R.floor then some 0 else (R.permitted p.level).map (p.hours / ·)

/-- Every level of the day is covered by the table. -/
def Regulation.Covered (R : Regulation) (day : List Period) : Prop :=
  ∀ p ∈ day, (R.fraction p).isSome

/-- The combined dose: the sum of the fractions (a level not covered counts as `0` here, and is
refused by `Check`). -/
def Regulation.dose (R : Regulation) (day : List Period) : ℚ :=
  (day.map fun p => (R.fraction p).getD 0).sum

/-- The limit: every level covered and a combined dose of at most one. -/
def Regulation.Holds (R : Regulation) (day : List Period) : Prop :=
  R.Covered day ∧ R.dose day ≤ 1

/-- The regulation as a `Rule` on a day's exposure. -/
def Regulation.rule (R : Regulation) : Rule (List Period) :=
  ⟨[⟨R.ref, fun _ => True, R.Holds⟩]⟩

/-- The check: non-negative times, every level covered, and a dose of at most one. -/
def Regulation.Check (R : Regulation) (day : List Period) : Prop :=
  (∀ p ∈ day, 0 ≤ p.hours) ∧ R.Holds day

instance (R : Regulation) (day : List Period) : Decidable (R.Check day) := by
  unfold Regulation.Check Regulation.Holds Regulation.Covered; infer_instance

/-- **The check gives compliance** with the transcribed limit. -/
theorem Regulation.complies {R : Regulation} {day : List Period} (h : R.Check day) :
    R.rule.Complies day := by
  intro r hr _
  simp only [Regulation.rule, List.mem_singleton] at hr
  subst hr
  exact h.2

/-- A period's fraction grows with its time, for a positive permitted time. -/
lemma fraction_mono {R : Regulation} {L h h' : ℚ} (hpos : ∀ r ∈ R.rows, 0 < r.hours)
    (hh : h ≤ h') :
    (R.fraction ⟨L, h⟩).getD 0 ≤ (R.fraction ⟨L, h'⟩).getD 0 := by
  unfold Regulation.fraction
  split_ifs
  · simp
  · unfold Regulation.permitted
    cases hf : R.rows.find? (fun r => decide (L ≤ r.level)) with
    | none => simp
    | some r =>
      have hr : 0 < r.hours := hpos r (List.mem_of_find?_eq_some hf)
      simp only [Option.map_some, Option.getD_some]
      exact div_le_div_of_nonneg_right hh hr.le

/-- **A shorter day at the same levels never has a larger dose.** -/
theorem dose_le_of_le {R : Regulation} (hpos : ∀ r ∈ R.rows, 0 < r.hours) :
    ∀ (a b : List Period), List.Forall₂ (fun p q => p.level = q.level ∧ p.hours ≤ q.hours) a b →
      R.dose a ≤ R.dose b
  | [], [], _ => le_rfl
  | p :: a, q :: b, .cons ⟨hl, hh⟩ h => by
    unfold Regulation.dose at *
    simp only [List.map_cons, List.sum_cons]
    have e : p = ⟨q.level, p.hours⟩ := by cases p; simp_all
    have e' : q = ⟨q.level, q.hours⟩ := rfl
    rw [e, e']
    exact add_le_add (fraction_mono hpos hh) (dose_le_of_le hpos a b h)

/-- 29 CFR 1910.95, Table G-16 and footnote 1. -/
def cfr1910Noise : RuleRef where
  issuer := "Occupational Safety and Health Administration (US Department of Labor)"
  identifier := "29 CFR 1910.95"
  edition := "as shown on osha.gov, last amended 73 FR 75584 (12 December 2008)"
  clause := "Table G-16 and its footnote 1"
  jurisdiction := .country .unitedStates
  force := .binding

/-- Regulations transcribed so far. -/
def regulations : List Regulation := [
  { country := .unitedStates
    name := "29-cfr-1910-95"
    ref := cfr1910Noise
    rows := [⟨90, 8⟩, ⟨92, 6⟩, ⟨95, 4⟩, ⟨97, 3⟩, ⟨100, 2⟩, ⟨102, 3 / 2⟩, ⟨105, 1⟩, ⟨110, 1 / 2⟩,
      ⟨115, 1 / 4⟩]
    floor := 80 }]

/-- The regulation of that country with that name, if transcribed. -/
def find? (c : Country) (name : String) : Option Regulation :=
  regulations.find? fun R => R.country = c ∧ R.name = name

end NoiseExposure

end Englib
