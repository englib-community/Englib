/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Catalog
public import Mathlib.Data.Rat.Defs

/-!
# Common electronic parts and their maximum ratings

Many circuits use the same few parts: the 1N4001–1N4007 rectifier diodes, the 1N4148 signal
diode, the 2N2222, 2N2907 and BC548 transistors, the NE555 timer. This catalog gives each its
kind and its main maximum ratings, so a design can name the part ("1N4007") and a check can
read its ratings, or propose another part of the same kind.

Ratings, one unit each: `voltage` (V: reverse voltage of a diode, collector–emitter voltage of
a transistor, highest supply of a timer), `current` (A: average forward current of a diode,
collector current of a transistor, output current of a timer), `power` (W, in free air at
25 °C where the source says so), `temperature` (°C, highest operating temperature).

## Main definitions

* `Components.Part`: a part's kind and ratings.
* `Components.parts`: the catalog.
* `Components.Part.rating?`: one rating of a part.

## Source

Wikipedia pages of each part, read on 2026-12-09: "1N400x rectifier diodes", "1N4148 signal
diode", "2N2222", "2N2907", "BC548", "555 timer IC" (the bipolar NE555). These pages quote
makers' datasheets; a real part's datasheet may differ by maker. The catalog is `secondary`.

## Tags

diode, transistor, timer, maximum ratings, catalog, 1N4007, 2N2222, NE555

## Summary

- Contents: common parts (1N4007, 2N2222A, NE555, …) and their maximum ratings (catalog)
- Results: catalog data; secondary source, to be checked

## Field

ANZSRC 2020 `400999`
-/

@[expose] public section

namespace Englib.Components

/-- A part: its kind and its maximum ratings. -/
structure Part where
  /-- Its kind, such as `rectifier diode`: parts of the same kind can replace each other. -/
  kind : String
  /-- Its ratings: quantity (`voltage`, `current`, `power`, `temperature`) and value. -/
  ratings : List (String × ℚ)
  deriving DecidableEq, Repr

/-- One rating of a part, if the catalog has it. -/
def Part.rating? (p : Part) (q : String) : Option ℚ := p.ratings.lookup q

/-- The 1N4001 to 1N4007 rectifier diodes: 1 A, reverse voltage from 50 V to 1000 V. -/
def rectifiers : List (String × Part) :=
  [("1N4001", 50), ("1N4002", 100), ("1N4003", 200), ("1N4004", 400), ("1N4005", 600),
    ("1N4006", 800), ("1N4007", 1000)].map fun (n, v) =>
    (n, ⟨"rectifier diode", [("voltage", v), ("current", 1)]⟩)

/-- **The catalog of common parts**, each kind from the weakest to the strongest. -/
def parts : Catalog Part where
  ref :=
    { rule := { issuer := "makers' datasheets", identifier := "maximum ratings",
                edition := "as quoted on Wikipedia, 2026-12-09", clause := "",
                jurisdiction := .none, force := .recommendation }
      name := "common electronic parts"
      version := 1
      source := .secondary "https://en.wikipedia.org (one page per part, listed in the file)" }
  items := rectifiers ++
    [("1N4148", ⟨"signal diode", [("voltage", 100), ("current", 1 / 5), ("power", 1 / 2)]⟩),
     ("BC548", ⟨"NPN transistor", [("voltage", 30), ("current", 1 / 10), ("power", 1 / 2)]⟩),
     ("2N2222A", ⟨"NPN transistor", [("voltage", 40), ("current", 3 / 5), ("power", 1 / 2)]⟩),
     ("2N2907", ⟨"PNP transistor", [("voltage", 60), ("current", 3 / 5), ("power", 2 / 5)]⟩),
     ("NE555", ⟨"timer", [("voltage", 16), ("current", 1 / 5), ("power", 3 / 5),
        ("temperature", 70)]⟩)]

/-- The first part of the same kind, in the catalog's order, whose rating `q` passes `ok`. -/
def replacement (kind q : String) (ok : ℚ → Bool) : Option String :=
  (parts.items.find? fun (_, p) => p.kind == kind && ((p.rating? q).map ok).getD false).map (·.1)

end Englib.Components
