/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Sprayer.Defs

/-!
# Sprayer certificates (JSON)

A `sprayer` certificate claims that a sprayer applies no more than the largest rate allowed (for
example the rate on the product label).

```json
{ "kind": "sprayer", "flow": {}, "speed": {}, "width": {}, "maxRate": {} }
```

Units: m³/s (total nozzle flow), m/s, m (swath width), m³ per m² (multiply by 10⁷ for L/ha).

## Main definitions

* `Cert.SprayerLit`, `Cert.VerifiedSprayer`, `Cert.verifySprayerJson`.

## Main statements

* `Cert.VerifiedSprayer.flow_le` (in `Englib.Cert.OtherEngineering.Sprayer.Meaning`): **the flow is
  at most `R v w`**.

## Tags

certificate, JSON, sprayer, application rate
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SprayerLit where
  /-- Must be `"sprayer"`. -/
  kind : String
  /-- Total nozzle flow (m³/s). -/
  flow : RatLit
  /-- Speed (m/s). -/
  speed : RatLit
  /-- Swath width (m). -/
  width : RatLit
  /-- Largest rate allowed (m³/m²). -/
  maxRate : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `sprayer` certificate. -/
structure VerifiedSprayer where
  /-- Total nozzle flow (m³/s). -/
  q : Rat
  /-- Speed (m/s). -/
  v : Rat
  /-- Swath width (m). -/
  w : Rat
  /-- Largest rate allowed (m³/m²). -/
  R : Rat
  /-- **Proof** of the check. -/
  ok : 0 < v ∧ 0 < w ∧ Sprayer.rateQ q v w ≤ R
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("flow", q)]

/-- Litres per hectare in one cubic metre per square metre. -/
def litresPerHectare : Rat := 10000000

/-- The rate in L/ha as a function of nozzle flow, speed and width, and those inputs by name,
for advice (`adviseOk`, `adviseFail`). -/
def sprayerModel (q v w : Rat) : (Array Rat → Rat) × Array (String × Rat) :=
  (fun xs => Sprayer.rateQ (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) * litresPerHectare,
    #[("flow", q), ("speed", v), ("width", w)])

/-- Validate a raw `sprayer` certificate. -/
def verifySprayer (c : SprayerLit) : Except String VerifiedSprayer := do
  unless c.kind = "sprayer" do throw s!"kind: expected \"sprayer\", got \"{c.kind}\""
  checkVector "data" #[c.flow, c.speed, c.width, c.maxRate] 4
  let q := c.flow.toRat
  let v := c.speed.toRat
  let w := c.width.toRat
  let R := c.maxRate.toRat
  let hs ← possible? [("flow", q)]
  if h : 0 < v ∧ 0 < w ∧ Sprayer.rateQ q v w ≤ R then
    pure ⟨q, v, w, R, h, hs.down⟩
  else
    unless decide (0 < v ∧ 0 < w) do throw "speed, width: must be positive"
    let (f, xs) := sprayerModel q v w
    let r := Sprayer.rateQ q v w * litresPerHectare
    throw s!"the rate is {showDecUp r 1} L/ha, more than the {showDec (R * litresPerHectare) 1} \
      L/ha allowed{beyondText r (R * litresPerHectare)}.\
      {adviseFail f xs (R * litresPerHectare) true}"

/-- `verifySprayer` of a certificate's JSON value. -/
def verifySprayerOfJson (j : Json) : Except String VerifiedSprayer := do
  let c ← fromJson? (α := SprayerLit) j
  verifySprayer c

/-- Parse a JSON string and `verifySprayer` it. -/
def verifySprayerJson (s : String) : Except String VerifiedSprayer := do
  let j ← Json.parse s
  verifySprayerOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringSprayer

open Englib.Run Englib.Cert

/-- Checks `sprayer` certificates. -/
def checkSprayer : KindCheck := .json fun j => do
  let V ← verifySprayerOfJson j
  pure ("within-rate",
    s!"  ({showShort V.v} m/s; {(fun (f, xs) => adviseOk f xs (V.R * litresPerHectare) true
      "rate in L/ha") (sprayerModel V.q V.v V.w)}; ",
    ["nozzle flow measured on the sprayer", "largest rate from the product label"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sprayer", check := checkSprayer }]

end Englib.Cert.Kinds.OtherEngineeringSprayer
