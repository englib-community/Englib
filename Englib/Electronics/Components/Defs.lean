/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Catalog

/-!
# Common electronic parts and their maximum ratings: definitions

The definitions of `Englib.Electronics.Components` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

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
  ratings : List (String × Rat)
  deriving DecidableEq, Repr

/-- One rating of a part, if the catalog has it. -/
def Part.rating? (p : Part) (q : String) : Option Rat := p.ratings.lookup q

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
def replacement (kind q : String) (ok : Rat → Bool) : Option String :=
  (parts.items.find? fun (_, p) => p.kind == kind && ((p.rating? q).map ok).getD false).map (·.1)

end Englib.Components
