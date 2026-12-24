/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.NoiseExposure.Defs

/-!
# Occupational noise dose certificates (JSON)

A `noise-dose` certificate gives a worker's day as periods at constant sound levels (dBA, slow
response) and hours, and claims that it respects the permissible exposure of a regulation in
`NoiseExposure.regulations`, chosen by country (ISO 3166-1 two-letter code) and name:

```json
{ "kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95",
  "periods": [{ "level": {...}, "hours": {...} }, ...] }
```

## Main definitions

* `Cert.NoiseDoseLit`, `Cert.VerifiedNoiseDose`, `Cert.verifyNoiseDoseJson`.

## Main statements

* `Cert.VerifiedNoiseDose.complies`: the day complies with the transcribed limit.

## Tags

certificate, occupational noise, noise dose, regulation, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open NoiseExposure

/-- One period of the day. -/
structure PeriodLit where
  /-- Sound level, dBA. -/
  level : RatLit
  /-- Time, hours. -/
  hours : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) noise dose certificate. -/
structure NoiseDoseLit where
  /-- Must be `"noise-dose"`. -/
  kind : String
  /-- ISO 3166-1 two-letter code. -/
  country : String
  /-- Name of a regulation of that country. -/
  law : String
  /-- The periods of the day. -/
  periods : Array PeriodLit
  deriving FromJson, ToJson, Repr

/-- A verified noise dose certificate. -/
structure VerifiedNoiseDose where
  /-- The regulation. -/
  regulation : Regulation
  /-- The day. -/
  day : List Period
  /-- **Proof** of the check. -/
  ok : regulation.Check day

/-- **The day complies** with the transcribed permissible exposure. -/
theorem VerifiedNoiseDose.complies (V : VerifiedNoiseDose) : V.regulation.rule.Complies V.day :=
  Regulation.complies V.ok

/-- Validate a raw noise dose certificate. -/
def verifyNoiseDose (c : NoiseDoseLit) : Except String VerifiedNoiseDose := do
  unless c.kind = "noise-dose" do
    throw s!"kind: expected \"noise-dose\", got \"{c.kind}\""
  let some k := Country.parse? c.country
    | throw s!"country: \"{c.country}\" is not an ISO 3166-1 two-letter code"
  let some R := NoiseExposure.find? k c.law
    | throw s!"law: no regulation \"{c.law}\" of {c.country} (known: \
        {NoiseExposure.regulations.map fun R => s!"{R.country.code} {R.name}"})"
  if c.periods.size = 0 then throw "periods: none given"
  if c.periods.any fun p => p.level.den == 0 || p.hours.den == 0 then
    throw "periods: zero denominator"
  let day : List Period := c.periods.toList.map fun p => ⟨p.level.toRat, p.hours.toRat⟩
  if day.any (·.hours < 0) then throw "periods: negative time"
  for p in day do
    if (R.fraction p).isNone then
      throw s!"{R.ref.clause}: {showShort p.level} dBA is above the table, not permitted here"
  if h : R.Check day then
    pure ⟨R, day, h⟩
  else
    throw s!"{R.ref.clause}: the combined dose is {showShort (R.dose day)}, more than 1 \
      (levels between rows read at the next row up, see the kind's page)"

/-- `verifyNoiseDose` of a certificate's JSON value. -/
def verifyNoiseDoseOfJson (j : Json) : Except String VerifiedNoiseDose := do
  let c ← fromJson? (α := NoiseDoseLit) j
  verifyNoiseDose c

/-- Parse a JSON string and `verifyNoiseDose` it. -/
def verifyNoiseDoseJson (s : String) : Except String VerifiedNoiseDose := do
  let j ← Json.parse s
  verifyNoiseDoseOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalNoiseExposure

open Englib.Run Englib.Cert

/-- Checks `noise-dose` certificates. -/
def checkNoiseDose : KindCheck := .json fun j => do
  let V ← verifyNoiseDoseOfJson j
  pure ("complies",
    s!"  (dose {showShort (V.regulation.dose V.day)}; ",
    ["the levels measured as the regulation requires (A-weighting, slow response)",
      "impulsive noise and the hearing conservation programme are other duties"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "noise-dose", check := checkNoiseDose }]

end Englib.Cert.Kinds.MechanicalNoiseExposure
