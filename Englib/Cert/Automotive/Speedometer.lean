/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.Tyre.Defs

/-!
# Speedometer error certificates (JSON)

A `speedometer-error` certificate claims that, with tyres of another diameter than the ones the
speedometer was set for, the true speed stays at most a limit whenever the speedometer shows at most
a given speed (`Englib.Automotive.Tyre`): the true speed is `v D' / D`. `Tyre.diameter` gives the
diameter from the marking (`205/55 R16`).

```json
{ "kind": "speedometer-error", "shown": {...}, "originalDiameter": {...}, "fittedDiameter": {...},
  "maxTrue": {...} }
```

Units: one speed unit; one length unit for both diameters.

## Main definitions

* `Cert.SpeedometerLit`, `Cert.VerifiedSpeedometer`, `Cert.verifySpeedometerJson`.

## Main statements

* `Cert.VerifiedSpeedometer.true_le` (in `Englib.Cert.Automotive.Speedometer.Meaning`): **the true
  speed is at most the limit** whenever the
  speedometer shows at most the speed given.

## Tags

certificate, JSON, tyre size, speedometer
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SpeedometerLit where
  /-- Must be `"speedometer-error"`. -/
  kind : String
  /-- Speed shown. -/
  shown : RatLit
  /-- Diameter the speedometer was set for. -/
  originalDiameter : RatLit
  /-- Diameter of the tyres fitted. -/
  fittedDiameter : RatLit
  /-- Largest true speed claimed. -/
  maxTrue : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the true speed at most the limit. -/
def SpeedometerCheck (v D D2 vmax : Rat) : Prop :=
  0 ≤ v ∧ 0 < D ∧ 0 ≤ D2 ∧ Tyre.trueSpeedQ v D D2 ≤ vmax

instance (v D D2 vmax : Rat) : Decidable (SpeedometerCheck v D D2 vmax) := by
  unfold SpeedometerCheck; infer_instance

/-- A verified `speedometer-error` certificate. -/
structure VerifiedSpeedometer where
  /-- Speed shown. -/
  v : Rat
  /-- Diameter the speedometer was set for. -/
  D : Rat
  /-- Diameter of the tyres fitted. -/
  D2 : Rat
  /-- Largest true speed claimed. -/
  vmax : Rat
  /-- **Proof** of the check. -/
  ok : SpeedometerCheck v D D2 vmax

/-- Validate a raw `speedometer-error` certificate. -/
def verifySpeedometer (c : SpeedometerLit) : Except String VerifiedSpeedometer := do
  unless c.kind = "speedometer-error" do
    throw s!"kind: expected \"speedometer-error\", got \"{c.kind}\""
  checkVector "data" #[c.shown, c.originalDiameter, c.fittedDiameter, c.maxTrue] 4
  let v := c.shown.toRat
  let D := c.originalDiameter.toRat
  let D2 := c.fittedDiameter.toRat
  let vmax := c.maxTrue.toRat
  if h : SpeedometerCheck v D D2 vmax then
    pure ⟨v, D, D2, vmax, h⟩
  else
    unless decide (0 ≤ v ∧ 0 ≤ D2) do throw "shown, fittedDiameter: must not be negative"
    unless decide (0 < D) do throw "originalDiameter: must be positive"
    let got := Tyre.trueSpeedQ v D D2
    throw s!"true speed: {showShort got}, above the {showShort vmax} claimed{beyondText got vmax}"

/-- `verifySpeedometer` of a certificate's JSON value. -/
def verifySpeedometerOfJson (j : Json) : Except String VerifiedSpeedometer := do
  let c ← fromJson? (α := SpeedometerLit) j
  verifySpeedometer c

/-- Parse a JSON string and `verifySpeedometer` it. -/
def verifySpeedometerJson (s : String) : Except String VerifiedSpeedometer := do
  let j ← Json.parse s
  verifySpeedometerOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveSpeedometer

open Englib.Run Englib.Cert

/-- Checks `speedometer-error` certificates. -/
def checkSpeedometer : KindCheck := .json fun j => do
  let V ← verifySpeedometerOfJson j
  pure ("within-limit",
    s!"  (true speed {showShort (Tyre.trueSpeedQ V.v V.D V.D2)}; ",
    ["diameters of new tyres at the right pressure: wear makes them smaller",
      "the speedometer exact for the original tyres; the rules on its tolerance are another check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "speedometer-error", check := checkSpeedometer }]

end Englib.Cert.Kinds.AutomotiveSpeedometer
