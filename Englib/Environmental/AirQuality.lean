/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Basic

/-!
# Limit values of ambient air quality

A limit value bounds the concentration of a pollutant averaged over a period (an hour, a day, a
calendar year) and allows it to be exceeded a given number of times per calendar year. The rule is
generic; a regulation enters as data, found by jurisdiction and name. Concentrations are in µg/m³.

## Main definitions

* `AirQuality.Pollutant`, `AirQuality.Period`, `AirQuality.Limit`, `AirQuality.Regulation`.
* `AirQuality.Series`: the averages of one pollutant over one period, for one calendar year at
  one sampling point.
* `AirQuality.exceedances`, `AirQuality.Limit.Holds`, `AirQuality.Regulation.rule`.
* `AirQuality.Regulation.Check`: a decidable check; `AirQuality.regulations`: the texts
  transcribed.

## Main statements

* `AirQuality.Regulation.complies`: **the check gives compliance** with every limit value of the
  regulation on that pollutant and period.

## Implementation notes

European Union: Directive (EU) 2024/2881 of 23 October 2024 on ambient air quality and cleaner
air for Europe, Annex I, Section 1, in our own words. Source read: the English text published by
the Publications Office of the EU (CELEX 32024L2881), on 14 December 2026. Two regulations:
`eu-2024-2881-2026` is Table 2, limit values to be attained by 11 December 2026;
`eu-2024-2881-2030` is Table 1, to be attained by 1 January 2030. Directive 2008/50/EC is repealed
by the same directive with effect from 12 December 2026 and is not transcribed.

Only the rows for PM2.5, PM10, nitrogen dioxide, sulphur dioxide and benzene are transcribed;
carbon monoxide (whose averaging rule is in a footnote), lead, the target values, the alert and
information thresholds, postponed deadlines (Article 18) and how sampling points are sited and
averages computed are not. **"Exceeded" is read as strictly above the limit value.** The
averages are inputs: that they were measured or modelled as the directive requires is evidence
outside this check. Not reviewed by a lawyer or an air quality expert.

## Tags

air quality, limit value, PM10, PM2.5, nitrogen dioxide, regulation, compliance

## Summary

- Contents: limit values of ambient air quality, jurisdiction as data; EU: Directive (EU)
  2024/2881, Annex I, Tables 1 and 2
- Results: compliance of a year of averages with every limit value on that pollutant and period

## Field

ANZSRC 2020 `401101`
-/

@[expose] public section

namespace Englib

namespace AirQuality

/-- Pollutants with a limit value transcribed. -/
inductive Pollutant where
  /-- Particulate matter of 2.5 µm or less. -/
  | pm25
  /-- Particulate matter of 10 µm or less. -/
  | pm10
  /-- Nitrogen dioxide. -/
  | no2
  /-- Sulphur dioxide. -/
  | so2
  /-- Benzene. -/
  | benzene
  deriving DecidableEq, Repr

/-- Averaging periods. -/
inductive Period where
  /-- One hour. -/
  | hour
  /-- One day. -/
  | day
  /-- One calendar year. -/
  | year
  deriving DecidableEq, Repr

/-- A limit value: at most `allowed` averages over `period` above `value` (µg/m³) in a calendar
year. A yearly limit allows none. -/
structure Limit where
  /-- Where it is written. -/
  ref : RuleRef
  /-- The pollutant. -/
  pollutant : Pollutant
  /-- The averaging period. -/
  period : Period
  /-- The limit value, µg/m³. -/
  value : ℚ
  /-- Exceedances allowed per calendar year. -/
  allowed : ℕ

/-- The averages of one pollutant over one period, for one calendar year at one sampling point
(µg/m³): one value for a yearly average, one per day or per hour otherwise. -/
structure Series where
  /-- The pollutant. -/
  pollutant : Pollutant
  /-- The averaging period. -/
  period : Period
  /-- The averages. -/
  values : List ℚ

/-- Number of averages strictly above `v`. -/
def exceedances (v : ℚ) (xs : List ℚ) : ℕ := (xs.filter fun x => decide (v < x)).length

/-- The limit value is respected by the averages. -/
def Limit.Holds (l : Limit) (s : Series) : Prop := exceedances l.value s.values ≤ l.allowed

/-- The limit concerns the pollutant and period of the series. -/
def Limit.Applies (l : Limit) (s : Series) : Prop := l.pollutant = s.pollutant ∧ l.period = s.period

instance (l : Limit) (s : Series) : Decidable (l.Holds s) := by unfold Limit.Holds; infer_instance

instance (l : Limit) (s : Series) : Decidable (l.Applies s) := by
  unfold Limit.Applies; infer_instance

/-- A regulation of ambient air quality. -/
structure Regulation where
  /-- Where it has force. -/
  jurisdiction : Jurisdiction
  /-- Name and version of the transcription. -/
  name : String
  /-- Its limit values. -/
  limits : List Limit

/-- The regulation as a `Rule` on series of averages. -/
def Regulation.rule (R : Regulation) : Rule Series :=
  ⟨R.limits.map fun l => ⟨l.ref, l.Applies, l.Holds⟩⟩

/-- The check: every limit value on the pollutant and period of the series holds. -/
def Regulation.Check (R : Regulation) (s : Series) : Prop :=
  ∀ l ∈ R.limits, l.Applies s → l.Holds s

instance (R : Regulation) (s : Series) : Decidable (R.Check s) := by
  unfold Regulation.Check; infer_instance

/-- **The check gives compliance** with every limit value of the regulation on that pollutant
and period. -/
theorem Regulation.complies {R : Regulation} {s : Series} (h : R.Check s) : R.rule.Complies s := by
  intro r hr
  simp only [Regulation.rule, List.mem_map] at hr
  obtain ⟨l, hl, rfl⟩ := hr
  exact h l hl

/-- A row of Directive (EU) 2024/2881, Annex I, Section 1. -/
def eu2881 (table : String) : RuleRef where
  issuer := "European Parliament and Council of the European Union"
  identifier := "Directive (EU) 2024/2881"
  edition := "of 23 October 2024"
  clause := "Annex I, Section 1, " ++ table
  jurisdiction := .europeanUnion
  force := .binding

/-- Regulations transcribed so far (µg/m³). -/
def regulations : List Regulation := [
  { jurisdiction := .europeanUnion
    name := "eu-2024-2881-2026"
    limits :=
      let t := eu2881 "Table 2"
      [⟨t, .pm25, .year, 25, 0⟩, ⟨t, .pm10, .day, 50, 35⟩, ⟨t, .pm10, .year, 40, 0⟩,
        ⟨t, .no2, .hour, 200, 18⟩, ⟨t, .no2, .year, 40, 0⟩, ⟨t, .so2, .hour, 350, 24⟩,
        ⟨t, .so2, .day, 125, 3⟩, ⟨t, .benzene, .year, 5, 0⟩] },
  { jurisdiction := .europeanUnion
    name := "eu-2024-2881-2030"
    limits :=
      let t := eu2881 "Table 1"
      [⟨t, .pm25, .day, 25, 18⟩, ⟨t, .pm25, .year, 10, 0⟩, ⟨t, .pm10, .day, 45, 18⟩,
        ⟨t, .pm10, .year, 20, 0⟩, ⟨t, .no2, .hour, 200, 3⟩, ⟨t, .no2, .day, 50, 18⟩,
        ⟨t, .no2, .year, 20, 0⟩, ⟨t, .so2, .hour, 350, 3⟩, ⟨t, .so2, .day, 50, 18⟩,
        ⟨t, .so2, .year, 20, 0⟩, ⟨t, .benzene, .year, 17 / 5, 0⟩] }]

/-- The regulation of that jurisdiction with that name, if transcribed. -/
def find? (j : Jurisdiction) (name : String) : Option Regulation :=
  regulations.find? fun R => R.jurisdiction = j ∧ R.name = name

end AirQuality

end Englib
