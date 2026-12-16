/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Rtd

/-!
# Resistance thermometer certificates (JSON)

An `rtd-temperature` certificate claims that a resistance thermometer reading a resistance is at
least a temperature above its reference, and so at any higher resistance
(`Englib.OtherEngineering.Rtd`): `(R / R₀ − 1) / α`.

```json
{ "kind": "rtd-temperature", "reference": {...}, "coefficient": {...}, "resistance": {...},
  "minTemperature": {...} }
```

Units: Ω, 1/K, K.

## Main definitions

* `Cert.RtdTemperatureLit`, `Cert.VerifiedRtdTemperature`, `Cert.verifyRtdTemperatureJson`.

## Main statements

* `Cert.VerifiedRtdTemperature.reads`: **the sensor is at least at the temperature claimed**.

## Tags

certificate, JSON, resistance thermometer, RTD, temperature
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RtdTemperatureLit where
  /-- Must be `"rtd-temperature"`. -/
  kind : String
  /-- Resistance at the reference (Ω). -/
  reference : RatLit
  /-- Coefficient (1/K). -/
  coefficient : RatLit
  /-- Resistance read (Ω). -/
  resistance : RatLit
  /-- Lowest temperature claimed (K above the reference). -/
  minTemperature : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive `R₀` and `α`, and the temperature read at least the claim. -/
def RtdTemperatureCheck (R0 alpha R T : ℚ) : Prop :=
  0 < R0 ∧ 0 < alpha ∧ T ≤ Rtd.temperature R0 alpha R

instance (R0 alpha R T : ℚ) : Decidable (RtdTemperatureCheck R0 alpha R T) := by
  unfold RtdTemperatureCheck; infer_instance

/-- A verified `rtd-temperature` certificate. -/
structure VerifiedRtdTemperature where
  /-- Resistance at the reference (Ω). -/
  R0 : ℚ
  /-- Coefficient (1/K). -/
  alpha : ℚ
  /-- Resistance read (Ω). -/
  R : ℚ
  /-- Lowest temperature claimed (K above the reference). -/
  T : ℚ
  /-- **Proof** of the check. -/
  ok : RtdTemperatureCheck R0 alpha R T

/-- **The sensor is at least at the temperature claimed**, and so at any higher reading. -/
theorem VerifiedRtdTemperature.reads (V : VerifiedRtdTemperature) {R' : ℚ} (h : V.R ≤ R') :
    V.T ≤ Rtd.temperature V.R0 V.alpha R' := by
  obtain ⟨hR, ha, hT⟩ := V.ok
  exact hT.trans (Rtd.temperature_mono hR ha h)

/-- Validate a raw `rtd-temperature` certificate. -/
def verifyRtdTemperature (cert : RtdTemperatureLit) : Except String VerifiedRtdTemperature := do
  unless cert.kind = "rtd-temperature" do
    throw s!"kind: expected \"rtd-temperature\", got \"{cert.kind}\""
  checkVector "data" #[cert.reference, cert.coefficient, cert.resistance, cert.minTemperature] 4
  let R0 := cert.reference.toRat
  let alpha := cert.coefficient.toRat
  let R := cert.resistance.toRat
  let T := cert.minTemperature.toRat
  if hok : RtdTemperatureCheck R0 alpha R T then
    pure ⟨R0, alpha, R, T, hok⟩
  else
    unless decide (0 < R0 ∧ 0 < alpha) do throw "reference, coefficient: must be positive"
    throw s!"temperature: {showShort (Rtd.temperature R0 alpha R)} K above the reference, less \
      than \
      the {showShort T} claimed"

/-- Parse a JSON string and `verifyRtdTemperature` it. -/
def verifyRtdTemperatureJson (s : String) : Except String VerifiedRtdTemperature := do
  let j ← Json.parse s
  let cert ← fromJson? (α := RtdTemperatureLit) j
  verifyRtdTemperature cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringRtdTemperature

open Englib.Run Englib.Cert

/-- Checks `rtd-temperature` certificates. -/
def checkRtdTemperature : KindCheck := .simple fun contents => do
  let V ← verifyRtdTemperatureJson contents
  pure ("reads",
    s!"  ({showShort (Rtd.temperature V.R0 V.alpha V.R)} K; ",
    ["the linear law: over wide ranges the standard curve of the sensor's class applies",
      "lead resistance and self-heating are corrected separately"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "rtd-temperature", check := checkRtdTemperature }]

end Englib.Cert.Kinds.OtherEngineeringRtdTemperature
