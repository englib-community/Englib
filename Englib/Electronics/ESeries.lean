/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Catalog
public import Mathlib.Data.Rat.Defs

/-!
# The E series of preferred values (resistors, capacitors)

Resistors and capacitors are sold in the values of the *E series*: E6, E12, E24 (two digits)
and E48, E96 (three digits), repeated in every power of ten. A resistor of 4.7 kΩ is an E12
(and E24) value; one of 4.75 kΩ is an E96 value; one of 4.71 kΩ is in no series and cannot be
bought off the shelf.

Each series usually comes with a tolerance: 20% for E6, 10% for E12, 5% for E24, 2% for E48,
1% for E96. A part's real tolerance is printed on it and may be tighter.

## Main definitions

* `ESeries`: the series E6, E12, E24, E48, E96, with `ESeries.mantissas` (one power of ten) and
  `ESeries.tolerancePct`.
* `ESeries.resistors`: the catalog of resistor values from 1 Ω to 9.76 MΩ.
* `ESeries.valueName`: how a value is written, such as `4.7 kΩ`.

## Source

The values for one power of ten and the usual tolerances are those of IEC 60063:2015 (third
edition), *as listed* on https://en.wikipedia.org/wiki/E_series_of_preferred_numbers (read on
2026-12-09). They have not yet been checked against the standard itself: `CatalogSource.secondary`.

## Tags

E series, preferred numbers, resistor, capacitor, IEC 60063, catalog

## Summary

- Contents: the resistor values sold (E6 to E96, IEC 60063)
- Results: catalog data; values from a secondary source, to be checked

## Field

ANZSRC 2020 `400999`
-/

@[expose] public section

namespace Englib

/-- A series of preferred values. -/
inductive ESeries where
  | e6 | e12 | e24 | e48 | e96
  deriving DecidableEq, Repr

namespace ESeries

/-- The values for one power of ten, in hundredths (so `470` is 4.70), from IEC 60063:2015 as
listed by the secondary source of this file. -/
def mantissas : ESeries → List Nat
  | e6 => [100, 150, 220, 330, 470, 680]
  | e12 => [100, 120, 150, 180, 220, 270, 330, 390, 470, 560, 680, 820]
  | e24 => [100, 110, 120, 130, 150, 160, 180, 200, 220, 240, 270, 300, 330, 360, 390, 430,
      470, 510, 560, 620, 680, 750, 820, 910]
  | e48 => [100, 105, 110, 115, 121, 127, 133, 140, 147, 154, 162, 169, 178, 187, 196, 205,
      215, 226, 237, 249, 261, 274, 287, 301, 316, 332, 348, 365, 383, 402, 422, 442, 464,
      487, 511, 536, 562, 590, 619, 649, 681, 715, 750, 787, 825, 866, 909, 953]
  | e96 => [100, 102, 105, 107, 110, 113, 115, 118, 121, 124, 127, 130, 133, 137, 140, 143,
      147, 150, 154, 158, 162, 165, 169, 174, 178, 182, 187, 191, 196, 200, 205, 210, 215,
      221, 226, 232, 237, 243, 249, 255, 261, 267, 274, 280, 287, 294, 301, 309, 316, 324,
      332, 340, 348, 357, 365, 374, 383, 392, 402, 412, 422, 432, 442, 453, 464, 475, 487,
      499, 511, 523, 536, 549, 562, 576, 590, 604, 619, 634, 649, 665, 681, 698, 715, 732,
      750, 768, 787, 806, 825, 845, 866, 887, 909, 931, 953, 976]

/-- The tolerance usually sold with the series, in percent (a part may be tighter). -/
def tolerancePct : ESeries → Nat
  | e6 => 20 | e12 => 10 | e24 => 5 | e48 => 2 | e96 => 1

/-- The series' name, such as `E24`. -/
def name : ESeries → String
  | e6 => "E6" | e12 => "E12" | e24 => "E24" | e48 => "E48" | e96 => "E96"

/-- The series named `s` (`E6`, …, `E96`), if any. -/
def ofName? (s : String) : Option ESeries :=
  [e6, e12, e24, e48, e96].find? (·.name == s)

/-- The powers of ten covered by the resistor catalog: from 1 Ω (`10^0`) up to the
megohms (`10^6`). -/
def decades : List Nat := List.range 7

/-- A number of hundredths written with at most two decimals: `470` is `4.7`, `1000` is `10`. -/
def hundredths (m : Nat) : String :=
  let whole := toString (m / 100)
  let frac := m % 100
  if frac = 0 then whole
  else if frac % 10 = 0 then s!"{whole}.{frac / 10}"
  else s!"{whole}.{if frac < 10 then "0" else ""}{frac}"

/-- How the value `m / 100 · 10^k` ohms is written: `47 Ω`, `4.7 kΩ`, `1 MΩ`. -/
def valueName (m k : Nat) : String :=
  -- the value in hundredths of the unit shown (Ω below 1000, then kΩ, then MΩ)
  let (scaled, unit) :=
    if k < 3 then (m * 10 ^ k, "Ω") else if k < 6 then (m * 10 ^ (k - 3), "kΩ")
    else (m * 10 ^ (k - 6), "MΩ")
  s!"{hundredths scaled} {unit}"

/-- **The catalog of resistor values of a series**, from 1 Ω up to the megohms, smallest first.
The data of each item is its value in ohms. -/
def resistors (s : ESeries) : Catalog ℚ where
  ref :=
    { rule := { issuer := "IEC", identifier := "IEC 60063", edition := "2015 (third edition)",
                clause := "preferred number series", jurisdiction := .none,
                force := .standard }
      name := s.name
      version := 1
      source := .secondary "https://en.wikipedia.org/wiki/E_series_of_preferred_numbers" }
  items := decades.flatMap fun k => s.mantissas.map fun m =>
    (valueName m k, (m : ℚ) * 10 ^ k / 100)

end ESeries

end Englib
