/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.SolarCell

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

* `Cert.VerifiedSolarEfficiency.efficient`: **the cell is at least as efficient as claimed**.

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
def SolarEfficiencyCheck (Pm Voc Isc G A eta : ℚ) : Prop :=
  0 < Voc * Isc ∧ Pm ≤ Voc * Isc ∧ 0 < G * A ∧ eta ≤ SolarCell.efficiency Pm G A

instance (Pm Voc Isc G A eta : ℚ) : Decidable (SolarEfficiencyCheck Pm Voc Isc G A eta) := by
  unfold SolarEfficiencyCheck; infer_instance

/-- A verified `solar-efficiency` certificate. -/
structure VerifiedSolarEfficiency where
  /-- Power at the maximum power point (W). -/
  Pm : ℚ
  /-- Open-circuit voltage (V). -/
  Voc : ℚ
  /-- Short-circuit current (A). -/
  Isc : ℚ
  /-- Irradiance (W/m²). -/
  G : ℚ
  /-- Cell area (m²). -/
  A : ℚ
  /-- Smallest efficiency claimed. -/
  eta : ℚ
  /-- **Proof** of the check. -/
  ok : SolarEfficiencyCheck Pm Voc Isc G A eta

/-- **The cell is at least as efficient as claimed**, with a fill factor at most 1. -/
theorem VerifiedSolarEfficiency.efficient (V : VerifiedSolarEfficiency) :
    V.eta ≤ SolarCell.efficiency V.Pm V.G V.A ∧ SolarCell.fillFactor V.Pm V.Voc V.Isc ≤ 1 :=
  ⟨V.ok.2.2.2, SolarCell.fillFactor_le_one V.ok.1 V.ok.2.1⟩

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
  if hok : SolarEfficiencyCheck Pm Voc Isc G A eta then
    pure ⟨Pm, Voc, Isc, G, A, eta, hok⟩
  else
    unless decide (0 < Voc * Isc) do throw "openVoltage, shortCurrent: must be positive"
    unless decide (Pm ≤ Voc * Isc) do
      throw "maxPower: more than Voc × Isc, the measurements disagree"
    unless decide (0 < G * A) do throw "irradiance, area: must be positive"
    throw s!"efficiency: {showShort (SolarCell.efficiency Pm G A * 100)}%, less than the \
      {showShort (eta * 100)}% claimed"

/-- Parse a JSON string and `verifySolarEfficiency` it. -/
def verifySolarEfficiencyJson (s : String) : Except String VerifiedSolarEfficiency := do
  let j ← Json.parse s
  let cert ← fromJson? (α := SolarEfficiencyLit) j
  verifySolarEfficiency cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsSolarEfficiency

open Englib.Run Englib.Cert

/-- Checks `solar-efficiency` certificates. -/
def checkSolarEfficiency : KindCheck := .simple fun contents => do
  let V ← verifySolarEfficiencyJson contents
  pure ("efficiency-ok",
    s!"  ({showShort (SolarCell.efficiency V.Pm V.G V.A * 100)}%; ",
    ["measured under the test conditions stated (irradiance, spectrum, cell temperature)",
      "the area definition (total or active) as in the test report"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "solar-efficiency", check := checkSolarEfficiency }]

end Englib.Cert.Kinds.ElectronicsSolarEfficiency
