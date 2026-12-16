/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Cert.Core.DesignCode
public import Englib.Environmental.AirQuality

/-!
# Ambient air quality certificates (JSON)

An `air-quality` certificate gives the averages of one pollutant over one period, for one calendar
year at one sampling point, in µg/m³, and claims that they respect every limit value of a
regulation in `AirQuality.regulations` on that pollutant and period, chosen by jurisdiction (an
ISO 3166 code or `"EU"`) and name:

```json
{ "kind": "air-quality", "jurisdiction": "EU", "law": "eu-2024-2881-2026",
  "pollutant": "pm10", "period": "day", "values": [{...}, ...] }
```

## Main definitions

* `Cert.AirQualityLit`, `Cert.VerifiedAirQuality`, `Cert.verifyAirQualityJson`.

## Main statements

* `Cert.VerifiedAirQuality.complies`: the averages comply with the transcribed limit values.

## Tags

certificate, air quality, limit value, regulation, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open AirQuality

/-- Raw (untrusted) air quality certificate. -/
structure AirQualityLit where
  /-- Must be `"air-quality"`. -/
  kind : String
  /-- ISO 3166-1 two-letter code or `"EU"`. -/
  jurisdiction : String
  /-- Name of a regulation of that jurisdiction. -/
  law : String
  /-- `"pm25"`, `"pm10"`, `"no2"`, `"so2"` or `"benzene"`. -/
  pollutant : String
  /-- `"hour"`, `"day"` or `"year"`. -/
  period : String
  /-- Averages over the period for one calendar year, µg/m³. -/
  values : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified air quality certificate. -/
structure VerifiedAirQuality where
  /-- The regulation. -/
  regulation : Regulation
  /-- The averages. -/
  series : Series
  /-- **Proof** of the check. -/
  ok : regulation.Check series

/-- **The averages comply** with every transcribed limit value on that pollutant and period. -/
theorem VerifiedAirQuality.complies (V : VerifiedAirQuality) :
    V.regulation.rule.Complies V.series :=
  Regulation.complies V.ok

/-- Read a pollutant. -/
def parsePollutant : String → Except String Pollutant
  | "pm25" => pure .pm25
  | "pm10" => pure .pm10
  | "no2" => pure .no2
  | "so2" => pure .so2
  | "benzene" => pure .benzene
  | s => throw s!"pollutant: unknown \"{s}\" (known: pm25, pm10, no2, so2, benzene)"

/-- Read an averaging period. -/
def parsePeriod : String → Except String Period
  | "hour" => pure .hour
  | "day" => pure .day
  | "year" => pure .year
  | s => throw s!"period: unknown \"{s}\" (known: hour, day, year)"

/-- The name of a period, for messages. -/
def periodName : Period → String
  | .hour => "hourly"
  | .day => "daily"
  | .year => "yearly"

/-- Validate a raw air quality certificate. -/
def verifyAirQuality (c : AirQualityLit) : Except String VerifiedAirQuality := do
  unless c.kind = "air-quality" do
    throw s!"kind: expected \"air-quality\", got \"{c.kind}\""
  let j ← parseJurisdiction c.jurisdiction
  let some R := AirQuality.find? j c.law
    | throw s!"law: no regulation \"{c.law}\" of {c.jurisdiction} (known: \
        {AirQuality.regulations.map (·.name)})"
  let p ← parsePollutant c.pollutant
  let per ← parsePeriod c.period
  if c.values.size = 0 then throw "values: no average given"
  checkVector "values" c.values c.values.size
  let xs := c.values.toList.map RatLit.toRat
  if xs.any (· < 0) then throw "values: negative concentration"
  let s : Series := ⟨p, per, xs⟩
  if (R.limits.filter fun l => decide (l.Applies s)).isEmpty then
    throw s!"law: {c.law} has no limit value for {c.pollutant} over a {c.period}"
  if h : R.Check s then
    pure ⟨R, s, h⟩
  else
    for l in R.limits do
      if decide (l.Applies s) ∧ ¬ decide (l.Holds s) then
        throw s!"{l.ref.clause}: {exceedances l.value xs} {periodName per} averages above \
          {showShort l.value} µg/m³, more than the {l.allowed} allowed"
    throw "check failed"

/-- Parse a JSON string and `verifyAirQuality` it. -/
def verifyAirQualityJson (s : String) : Except String VerifiedAirQuality := do
  let j ← Json.parse s
  let c ← fromJson? (α := AirQualityLit) j
  verifyAirQuality c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalAirQuality

open Englib.Run Englib.Cert

/-- Checks `air-quality` certificates. -/
def checkAirQuality : KindCheck := .simple fun contents => do
  let V ← verifyAirQualityJson contents
  pure ("complies",
    s!"  ({V.regulation.name}, {V.series.values.length} averages; ",
    ["the averages measured or modelled as the directive requires (siting, methods)",
      "the transcription of the limit values, not reviewed by a lawyer"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "air-quality", check := checkAirQuality }]

end Englib.Cert.Kinds.EnvironmentalAirQuality
