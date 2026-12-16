/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance

/-!
# Permissible noise exposure of workers: definitions

The definitions of `Englib.Mechanical.NoiseExposure` (see there for what they mean, the text
transcribed and how it is read), without its theorems, so that the checker runs them without
Mathlib.

## Field

ANZSRC 2020 `401701`
-/

@[expose] public section

namespace Englib

namespace NoiseExposure

/-- A row of a table: at `level` dBA, at most `hours` a day. -/
structure Row where
  /-- Sound level, dBA. -/
  level : Rat
  /-- Time permitted, hours a day. -/
  hours : Rat

/-- A period of a day spent at one level. -/
structure Period where
  /-- Sound level, dBA. -/
  level : Rat
  /-- Time spent, hours. -/
  hours : Rat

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
  floor : Rat

/-- Time permitted at level `L`: that of the first row at or above `L`; `none` above the table.
Levels below `floor` are not counted (`none` is never returned for them, see `fraction`). -/
def Regulation.permitted (R : Regulation) (L : Rat) : Option Rat :=
  (R.rows.find? fun r => decide (L ≤ r.level)).map (·.hours)

/-- Fraction of the day's allowance used by a period, if its level is covered. -/
def Regulation.fraction (R : Regulation) (p : Period) : Option Rat :=
  if p.level < R.floor then some 0 else (R.permitted p.level).map (p.hours / ·)

/-- Every level of the day is covered by the table. -/
def Regulation.Covered (R : Regulation) (day : List Period) : Prop :=
  ∀ p ∈ day, (R.fraction p).isSome

/-- The combined dose: the sum of the fractions (a level not covered counts as `0` here, and is
refused by `Check`). -/
def Regulation.dose (R : Regulation) (day : List Period) : Rat :=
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
