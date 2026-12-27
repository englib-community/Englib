/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.SolarCell.Defs

/-!
# Solar cell efficiency certificates (JSON)

A `solar-efficiency` certificate claims that a solar cell converts at least a share of the light
(`Englib.Electronics.SolarCell`): the efficiency is `Pmax / (G A)`, equal to the fill factor times
`Voc Isc / (G A)`, with a fill factor at most 1.

```json
{ "kind": "solar-efficiency", "maxPower": {...}, "openVoltage": {...}, "shortCurrent": {...},
  "irradiance": {...}, "area": {...}, "minEfficiency": {...} }
```

Units: W, V, A, W/m², m².

## Main definitions

* `Cert.SolarEfficiencyLit`, `Cert.VerifiedSolarEfficiency`, `Cert.verifySolarEfficiencyJson`.

## Main statements

* `Cert.VerifiedSolarEfficiency.efficient` (in `Englib.Cert.Electronics.SolarEfficiency.Meaning`):
  **the cell is at least as efficient as claimed**.

## Tags

certificate, JSON, solar cell, efficiency, fill factor
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SolarEfficiencyLit where
  /-- Must be `"solar-efficiency"`. -/
  kind : String
  /-- Power at the maximum power point (W). -/
  maxPower : RatLit
  /-- Open-circuit voltage (V). -/
  openVoltage : RatLit
  /-- Short-circuit current (A). -/
  shortCurrent : RatLit
  /-- Irradiance (W/m²). -/
  irradiance : RatLit
  /-- Cell area (m²). -/
  area : RatLit
  /-- Smallest efficiency claimed. -/
  minEfficiency : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: consistent measurements and the efficiency at least the claim. -/
def SolarEfficiencyCheck (Pm Voc Isc G A eta : Rat) : Prop :=
  0 < Voc * Isc ∧ Pm ≤ Voc * Isc ∧ 0 < G * A ∧ eta ≤ SolarCell.efficiencyQ Pm G A

instance (Pm Voc Isc G A eta : Rat) : Decidable (SolarEfficiencyCheck Pm Voc Isc G A eta) := by
  unfold SolarEfficiencyCheck; infer_instance

/-- A verified `solar-efficiency` certificate. -/
structure VerifiedSolarEfficiency where
  /-- Power at the maximum power point (W). -/
  Pm : Rat
  /-- Open-circuit voltage (V). -/
  Voc : Rat
  /-- Short-circuit current (A). -/
  Isc : Rat
  /-- Irradiance (W/m²). -/
  G : Rat
  /-- Cell area (m²). -/
  A : Rat
  /-- Smallest efficiency claimed. -/
  eta : Rat
  /-- **Proof** of the check. -/
  ok : SolarEfficiencyCheck Pm Voc Isc G A eta
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("efficiency computed", SolarCell.efficiencyQ Pm G A)]

/-- Validate a raw `solar-efficiency` certificate. -/
def verifySolarEfficiency (cert : SolarEfficiencyLit) : Except String VerifiedSolarEfficiency := do
  unless cert.kind = "solar-efficiency" do
    throw s!"kind: expected \"solar-efficiency\", got \"{cert.kind}\""
  checkVector "data" #[cert.maxPower, cert.openVoltage, cert.shortCurrent, cert.irradiance,
    cert.area, cert.minEfficiency] 6
  let Pm := cert.maxPower.toRat
  let Voc := cert.openVoltage.toRat
  let Isc := cert.shortCurrent.toRat
  let G := cert.irradiance.toRat
  let A := cert.area.toRat
  let eta := cert.minEfficiency.toRat
  let hs ← possible? [] [("efficiency computed", SolarCell.efficiencyQ Pm G A)]
  if hok : SolarEfficiencyCheck Pm Voc Isc G A eta then
    pure ⟨Pm, Voc, Isc, G, A, eta, hok, hs.down⟩
  else
    unless decide (0 < Voc * Isc) do throw "openVoltage, shortCurrent: must be positive"
    unless decide (Pm ≤ Voc * Isc) do
      throw "maxPower: more than Voc × Isc, the measurements disagree"
    unless decide (0 < G * A) do throw "irradiance, area: must be positive"
    throw s!"efficiency: {showShort (SolarCell.efficiencyQ Pm G A * 100)}%, less than the \
      {showShort (eta * 100)}% claimed"

/-- `verifySolarEfficiency` of a certificate's JSON value. -/
def verifySolarEfficiencyOfJson (j : Json) : Except String VerifiedSolarEfficiency := do
  let cert ← fromJson? (α := SolarEfficiencyLit) j
  verifySolarEfficiency cert

/-- Parse a JSON string and `verifySolarEfficiency` it. -/
def verifySolarEfficiencyJson (s : String) : Except String VerifiedSolarEfficiency := do
  let j ← Json.parse s
  verifySolarEfficiencyOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsSolarEfficiency

open Englib.Run Englib.Cert

/-- Checks `solar-efficiency` certificates. -/
def checkSolarEfficiency : KindCheck := .json fun j => do
  let V ← verifySolarEfficiencyOfJson j
  pure ("efficiency-ok",
    s!"  ({showShort (SolarCell.efficiencyQ V.Pm V.G V.A * 100)}%; ",
    ["measured under the test conditions stated (irradiance, spectrum, cell temperature)",
      "the area definition (total or active) as in the test report"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "solar-efficiency", check := checkSolarEfficiency }]

end Englib.Cert.Kinds.ElectronicsSolarEfficiency
