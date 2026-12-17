/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance

/-!
# Limit values of ambient air quality: definitions

The definitions of `Englib.Environmental.AirQuality` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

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
  value : Rat
  /-- Exceedances allowed per calendar year. -/
  allowed : Nat

/-- The averages of one pollutant over one period, for one calendar year at one sampling point
(µg/m³): one value for a yearly average, one per day or per hour otherwise. -/
structure Series where
  /-- The pollutant. -/
  pollutant : Pollutant
  /-- The averaging period. -/
  period : Period
  /-- The averages. -/
  values : List Rat

/-- Number of averages strictly above `v`. -/
def exceedances (v : Rat) (xs : List Rat) : Nat := (xs.filter fun x => decide (v < x)).length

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
