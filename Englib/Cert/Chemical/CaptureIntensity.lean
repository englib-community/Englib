/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.CarbonCapture

/-!
# Carbon capture intensity certificates (JSON)

A `capture-intensity` certificate claims that a power plant with carbon capture emits at most a
given mass of CO₂ per useful MWh, and so with any larger captured share
(`Englib.Chemical.CarbonCapture`): capturing a share `c` costs a share `p` of the output, so the
intensity is `e (1 − c) / (1 − p)`.

```json
{ "kind": "capture-intensity", "intensity": {...}, "captured": {...}, "penalty": {...},
  "maxIntensity": {...} }
```

Units: t CO₂ per MWh for `e` and the claim; the shares are fractions.

## Main definitions

* `Cert.CaptureIntensityLit`, `Cert.VerifiedCaptureIntensity`, `Cert.verifyCaptureIntensityJson`.

## Main statements

* `Cert.VerifiedCaptureIntensity.intensity_le`: **the plant emits at most the claim per useful
  MWh**, with this captured share and any larger one.

## Tags

certificate, JSON, carbon capture, emission intensity
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CaptureIntensityLit where
  /-- Must be `"capture-intensity"`. -/
  kind : String
  /-- Intensity without capture (t/MWh). -/
  intensity : RatLit
  /-- Share of the CO₂ captured. -/
  captured : RatLit
  /-- Share of the output used by the capture. -/
  penalty : RatLit
  /-- Largest intensity claimed (t/MWh). -/
  maxIntensity : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the intensity at most the claim. -/
def CaptureIntensityCheck (e cap p Imax : ℚ) : Prop :=
  0 ≤ e ∧ 0 ≤ cap ∧ cap ≤ 1 ∧ 0 ≤ p ∧ p < 1 ∧ CarbonCapture.intensity e cap p ≤ Imax

instance (e cap p Imax : ℚ) : Decidable (CaptureIntensityCheck e cap p Imax) := by
  unfold CaptureIntensityCheck; infer_instance

/-- A verified `capture-intensity` certificate. -/
structure VerifiedCaptureIntensity where
  /-- Intensity without capture (t/MWh). -/
  e : ℚ
  /-- Share of the CO₂ captured. -/
  cap : ℚ
  /-- Share of the output used by the capture. -/
  p : ℚ
  /-- Largest intensity claimed (t/MWh). -/
  Imax : ℚ
  /-- **Proof** of the check. -/
  ok : CaptureIntensityCheck e cap p Imax

/-- **The plant emits at most the claim per useful MWh**, with this captured share and any larger
one. -/
theorem VerifiedCaptureIntensity.intensity_le (V : VerifiedCaptureIntensity) {c' : ℚ}
    (h : V.cap ≤ c') : CarbonCapture.intensity V.e c' V.p ≤ V.Imax :=
  (CarbonCapture.intensity_anti V.ok.1 V.ok.2.2.2.2.1 h).trans V.ok.2.2.2.2.2

/-- Validate a raw `capture-intensity` certificate. -/
def verifyCaptureIntensity (c : CaptureIntensityLit) : Except String VerifiedCaptureIntensity := do
  unless c.kind = "capture-intensity" do
    throw s!"kind: expected \"capture-intensity\", got \"{c.kind}\""
  checkVector "data" #[c.intensity, c.captured, c.penalty, c.maxIntensity] 4
  let e := c.intensity.toRat
  let cap := c.captured.toRat
  let p := c.penalty.toRat
  let Imax := c.maxIntensity.toRat
  if h : CaptureIntensityCheck e cap p Imax then
    pure ⟨e, cap, p, Imax, h⟩
  else
    unless decide (0 ≤ e ∧ 0 ≤ cap ∧ 0 ≤ p) do
      throw "intensity, captured, penalty: must not be negative"
    unless decide (cap ≤ 1) do throw "captured: must be at most 1"
    unless decide (p < 1) do throw "penalty: must be below 1"
    let got := CarbonCapture.intensity e cap p
    throw s!"intensity: {showShort got} t/MWh, above the {showShort Imax} claimed\
      {beyondText got Imax}"

/-- Parse a JSON string and `verifyCaptureIntensity` it. -/
def verifyCaptureIntensityJson (s : String) : Except String VerifiedCaptureIntensity := do
  let j ← Json.parse s
  let c ← fromJson? (α := CaptureIntensityLit) j
  verifyCaptureIntensity c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalCaptureIntensity

open Englib.Run Englib.Cert

/-- Checks `capture-intensity` certificates. -/
def checkCaptureIntensity : KindCheck := .simple fun contents => do
  let V ← verifyCaptureIntensityJson contents
  pure ("intensity-ok",
    s!"  ({showShort (CarbonCapture.intensity V.e V.cap V.p)} t/MWh; ",
    ["stack emissions only: storage leaks and the fuel chain are not counted",
      "captured share and penalty at the same load"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "capture-intensity", check := checkCaptureIntensity }]

end Englib.Cert.Kinds.ChemicalCaptureIntensity
