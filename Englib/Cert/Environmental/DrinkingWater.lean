/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Cert.Core.DesignCode
public import Englib.Environmental.DrinkingWater.Defs

/-!
# Drinking water certificates (JSON)

A `drinking-water` certificate gives a sample of water, its date and place and the concentrations
measured, in mg/L, and claims that it respects every clause that applies to it of a regulation in
`DrinkingWater.regulations`, chosen by jurisdiction (an ISO 3166 code or `"EU"`) and name:

```json
{ "kind": "drinking-water", "jurisdiction": "EU", "law": "eu-2020-2184",
  "date": 20261214, "exWorks": false,
  "measured": [{ "parameter": "nitrate", "value": {...} }, ...] }
```

## Main definitions

* `Cert.DrinkingWaterLit`, `Cert.VerifiedDrinkingWater`, `Cert.verifyDrinkingWaterJson`.

## Main statements

* `Cert.VerifiedDrinkingWater.complies` (in `Englib.Cert.Environmental.DrinkingWater.Meaning`): the
  sample complies with the transcribed clauses.

## Tags

certificate, drinking water, parametric value, regulation, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open DrinkingWater

/-- One concentration measured. -/
structure MeasuredLit where
  /-- `"nitrate"`, `"nitrite"`, `"arsenic"`, `"antimony"`, `"benzene"` or `"lead"`. -/
  parameter : String
  /-- Concentration, mg/L. -/
  value : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) drinking water certificate. -/
structure DrinkingWaterLit where
  /-- Must be `"drinking-water"`. -/
  kind : String
  /-- ISO 3166-1 two-letter code or `"EU"`. -/
  jurisdiction : String
  /-- Name of a regulation of that jurisdiction. -/
  law : String
  /-- Date of the sample, `yyyymmdd`. -/
  date : Nat
  /-- Taken at the outlet of a water treatment works. -/
  exWorks : Bool
  /-- Concentrations measured. -/
  measured : Array MeasuredLit
  deriving FromJson, ToJson, Repr

/-- A verified drinking water certificate. -/
structure VerifiedDrinkingWater where
  /-- The regulation. -/
  regulation : Regulation
  /-- The sample. -/
  sample : Sample
  /-- **Proof** of the check. -/
  ok : regulation.Check sample

/-- Read a parameter. -/
def parseParameter : String → Except String Parameter
  | "nitrate" => pure .nitrate
  | "nitrite" => pure .nitrite
  | "arsenic" => pure .arsenic
  | "antimony" => pure .antimony
  | "benzene" => pure .benzene
  | "lead" => pure .lead
  | s => throw s!"parameter: unknown \"{s}\" (known: nitrate, nitrite, arsenic, antimony, \
      benzene, lead)"

/-- The name of a parameter, for messages. -/
def parameterName : Parameter → String
  | .nitrate => "nitrate"
  | .nitrite => "nitrite"
  | .arsenic => "arsenic"
  | .antimony => "antimony"
  | .benzene => "benzene"
  | .lead => "lead"

/-- A clause, in words, for messages. -/
def clauseText : Clause → String
  | .value _ p v _ _ => s!"{parameterName p} at most {showShort v} mg/L"
  | .combined _ n m => s!"nitrate/{showShort n} + nitrite/{showShort m} at most 1"
  | .exWorks _ p v => s!"{parameterName p} at most {showShort v} mg/L ex water treatment works"

/-- Validate a raw drinking water certificate. -/
def verifyDrinkingWater (c : DrinkingWaterLit) : Except String VerifiedDrinkingWater := do
  unless c.kind = "drinking-water" do
    throw s!"kind: expected \"drinking-water\", got \"{c.kind}\""
  let j ← parseJurisdiction c.jurisdiction
  let some R := DrinkingWater.find? j c.law
    | throw s!"law: no regulation \"{c.law}\" of {c.jurisdiction} (known: \
        {DrinkingWater.regulations.map (·.name)})"
  unless 19000101 ≤ c.date ∧ c.date ≤ 99991231 do throw "date: expected yyyymmdd"
  if c.measured.size = 0 then throw "measured: no concentration given"
  let mut conc : List (Parameter × Rat) := []
  for m in c.measured do
    let p ← parseParameter m.parameter
    if m.value.den = 0 then throw s!"{m.parameter}: zero denominator"
    let x := m.value.toRat
    if x < 0 then throw s!"{m.parameter}: negative concentration"
    if (conc.lookup p).isSome then throw s!"{m.parameter}: given twice"
    conc := conc ++ [(p, x)]
  let s : Sample := ⟨c.date, c.exWorks, conc⟩
  if h : R.Check s then
    pure ⟨R, s, h⟩
  else
    for cl in R.clauses do
      if decide (cl.Applies s) ∧ ¬ decide (cl.Holds s) then
        throw s!"{cl.ref.clause}: not met ({clauseText cl})"
    throw "check failed"

/-- `verifyDrinkingWater` of a certificate's JSON value. -/
def verifyDrinkingWaterOfJson (j : Json) : Except String VerifiedDrinkingWater := do
  let c ← fromJson? (α := DrinkingWaterLit) j
  verifyDrinkingWater c

/-- Parse a JSON string and `verifyDrinkingWater` it. -/
def verifyDrinkingWaterJson (s : String) : Except String VerifiedDrinkingWater := do
  let j ← Json.parse s
  verifyDrinkingWaterOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalDrinkingWater

open Englib.Run Englib.Cert

/-- Checks `drinking-water` certificates. -/
def checkDrinkingWater : KindCheck := .json fun j => do
  let V ← verifyDrinkingWaterOfJson j
  pure ("complies",
    s!"  ({V.regulation.name}, {V.sample.conc.length} parameters; ",
    ["the sample taken and analysed as the directive requires, at its point of compliance",
      "parameters not measured are not checked; the transcription is not reviewed by a lawyer"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "drinking-water", check := checkDrinkingWater }]

end Englib.Cert.Kinds.EnvironmentalDrinkingWater
