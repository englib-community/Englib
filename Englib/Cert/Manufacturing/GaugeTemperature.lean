/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Precision.Defs

/-!
# Measurement temperature error certificates (JSON)

A `gauge-temperature` certificate claims that measuring a part away from the reference temperature
reads within a tolerance of its length at that temperature (`Englib.Manufacturing.Precision`): part
and scale expand with their own coefficients, and the reading is `L (1 + αp Δ) / (1 + αs Δ)`.

```json
{ "kind": "gauge-temperature", "length": {...}, "partExpansion": {...}, "scaleExpansion": {...},
  "offset": {...}, "tolerance": {...} }
```

Units: mm, 1/K, K.

## Main definitions

* `Cert.GaugeTemperatureLit`, `Cert.VerifiedGaugeTemperature`, `Cert.verifyGaugeTemperatureJson`.

## Main statements

* `Cert.VerifiedGaugeTemperature.within`: **the reading is within the tolerance claimed**.

## Tags

certificate, JSON, metrology, thermal expansion, gauge
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure GaugeTemperatureLit where
  /-- Must be `"gauge-temperature"`. -/
  kind : String
  /-- Length at the reference temperature (mm). -/
  length : RatLit
  /-- Expansion coefficient of the part (1/K). -/
  partExpansion : RatLit
  /-- Expansion coefficient of the scale (1/K). -/
  scaleExpansion : RatLit
  /-- Temperature minus the reference (K). -/
  offset : RatLit
  /-- Largest error claimed (mm). -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the scale does not vanish and the error at most the tolerance. -/
def GaugeTemperatureCheck (L aPart aScale dT tol : Rat) : Prop :=
  0 < 1 + aScale * dT ∧ (Precision.readingQ L aPart aScale dT - L).abs ≤ tol

instance (L aPart aScale dT tol : Rat) : Decidable
    (GaugeTemperatureCheck L aPart aScale dT tol) := by
  unfold GaugeTemperatureCheck; infer_instance

/-- A verified `gauge-temperature` certificate. -/
structure VerifiedGaugeTemperature where
  /-- Length at the reference temperature (mm). -/
  L : Rat
  /-- Expansion coefficient of the part (1/K). -/
  aPart : Rat
  /-- Expansion coefficient of the scale (1/K). -/
  aScale : Rat
  /-- Temperature minus the reference (K). -/
  dT : Rat
  /-- Largest error claimed (mm). -/
  tol : Rat
  /-- **Proof** of the check. -/
  ok : GaugeTemperatureCheck L aPart aScale dT tol

/-- **The reading is within the tolerance claimed.** -/
theorem VerifiedGaugeTemperature.within (V : VerifiedGaugeTemperature) :
    (Precision.readingQ V.L V.aPart V.aScale V.dT - V.L).abs ≤ V.tol :=
  V.ok.2

/-- Validate a raw `gauge-temperature` certificate. -/
def verifyGaugeTemperature (cert : GaugeTemperatureLit) :
    Except String VerifiedGaugeTemperature := do
  unless cert.kind = "gauge-temperature" do
    throw s!"kind: expected \"gauge-temperature\", got \"{cert.kind}\""
  checkVector "data" #[cert.length, cert.partExpansion, cert.scaleExpansion, cert.offset,
    cert.tolerance] 5
  let L := cert.length.toRat
  let aPart := cert.partExpansion.toRat
  let aScale := cert.scaleExpansion.toRat
  let dT := cert.offset.toRat
  let tol := cert.tolerance.toRat
  if hok : GaugeTemperatureCheck L aPart aScale dT tol then
    pure ⟨L, aPart, aScale, dT, tol, hok⟩
  else
    unless decide (0 < 1 + aScale * dT) do throw "scaleExpansion, offset: 1 + αs Δ must be positive"
    throw s!"error: {showShort (Precision.readingQ L aPart aScale dT - L)} mm at {showShort dT} \
      K from the reference, more than the {showShort tol} mm claimed"

/-- `verifyGaugeTemperature` of a certificate's JSON value. -/
def verifyGaugeTemperatureOfJson (j : Json) : Except String VerifiedGaugeTemperature := do
  let cert ← fromJson? (α := GaugeTemperatureLit) j
  verifyGaugeTemperature cert

/-- Parse a JSON string and `verifyGaugeTemperature` it. -/
def verifyGaugeTemperatureJson (s : String) : Except String VerifiedGaugeTemperature := do
  let j ← Json.parse s
  verifyGaugeTemperatureOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingGaugeTemperature

open Englib.Run Englib.Cert

/-- Checks `gauge-temperature` certificates. -/
def checkGaugeTemperature : KindCheck := .json fun j => do
  let V ← verifyGaugeTemperatureOfJson j
  pure ("within",
    s!"  (error {showShort (Precision.readingQ V.L V.aPart V.aScale V.dT - V.L)} mm; ",
    ["part and scale at one uniform temperature; gradients add errors",
      "the reference temperature from the standard that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "gauge-temperature", check := checkGaugeTemperature }]

end Englib.Cert.Kinds.ManufacturingGaugeTemperature
