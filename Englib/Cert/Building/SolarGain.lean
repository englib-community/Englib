/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.SolarGain

/-!
# Window solar gain certificates (JSON)

A `solar-gain` certificate claims that a window lets in at most a solar gain, and so does any more
shaded window (`Englib.Building.SolarGain`): the gain is `f g A I`.

```json
{ "kind": "solar-gain", "shading": {...}, "transmittance": {...}, "area": {...}, "irradiance":
  {...}, "maxGain": {...} }
```

Units: m², W/m², W.

## Main definitions

* `Cert.SolarGainLit`, `Cert.VerifiedSolarGain`, `Cert.verifySolarGainJson`.

## Main statements

* `Cert.VerifiedSolarGain.within`: **the window lets in at most the gain claimed**.

## Tags

certificate, JSON, solar gain, window, shading
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SolarGainLit where
  /-- Must be `"solar-gain"`. -/
  kind : String
  /-- Shading factor (1 without shading). -/
  shading : RatLit
  /-- Total solar energy transmittance. -/
  transmittance : RatLit
  /-- Window area (m²). -/
  area : RatLit
  /-- Irradiance on the window (W/m²). -/
  irradiance : RatLit
  /-- Largest gain claimed (W). -/
  maxGain : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `g A I ≥ 0` and the gain at most the claim. -/
def SolarGainCheck (f gv A I Q : ℚ) : Prop :=
  0 ≤ gv * A * I ∧ SolarGain.gain f gv A I ≤ Q

instance (f gv A I Q : ℚ) : Decidable (SolarGainCheck f gv A I Q) := by
  unfold SolarGainCheck; infer_instance

/-- A verified `solar-gain` certificate. -/
structure VerifiedSolarGain where
  /-- Shading factor (1 without shading). -/
  f : ℚ
  /-- Total solar energy transmittance. -/
  gv : ℚ
  /-- Window area (m²). -/
  A : ℚ
  /-- Irradiance on the window (W/m²). -/
  I : ℚ
  /-- Largest gain claimed (W). -/
  Q : ℚ
  /-- **Proof** of the check. -/
  ok : SolarGainCheck f gv A I Q

/-- **The window lets in at most the gain claimed**, and so does any more shaded one. -/
theorem VerifiedSolarGain.within (V : VerifiedSolarGain) {f' : ℚ} (h : f' ≤ V.f) :
    SolarGain.gain f' V.gv V.A V.I ≤ V.Q := by
  obtain ⟨h0, hQ⟩ := V.ok
  refine le_trans ?_ hQ
  unfold SolarGain.gain
  have : f' * (V.gv * V.A * V.I) ≤ V.f * (V.gv * V.A * V.I) := mul_le_mul_of_nonneg_right h h0
  linarith [show f' * V.gv * V.A * V.I = f' * (V.gv * V.A * V.I) by ring,
    show V.f * V.gv * V.A * V.I = V.f * (V.gv * V.A * V.I) by ring]

/-- Validate a raw `solar-gain` certificate. -/
def verifySolarGain (cert : SolarGainLit) : Except String VerifiedSolarGain := do
  unless cert.kind = "solar-gain" do
    throw s!"kind: expected \"solar-gain\", got \"{cert.kind}\""
  checkVector "data" #[cert.shading, cert.transmittance, cert.area, cert.irradiance, cert.maxGain] 5
  let f := cert.shading.toRat
  let gv := cert.transmittance.toRat
  let A := cert.area.toRat
  let I := cert.irradiance.toRat
  let Q := cert.maxGain.toRat
  if hok : SolarGainCheck f gv A I Q then
    pure ⟨f, gv, A, I, Q, hok⟩
  else
    unless decide (0 ≤ gv * A * I) do
      throw "transmittance, area, irradiance: their product must not be negative"
    let got := SolarGain.gain f gv A I
    throw s!"gain: {showShort got} W, more than the {showShort Q} W claimed{beyondText got Q}"

/-- Parse a JSON string and `verifySolarGain` it. -/
def verifySolarGainJson (s : String) : Except String VerifiedSolarGain := do
  let j ← Json.parse s
  let cert ← fromJson? (α := SolarGainLit) j
  verifySolarGain cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingSolarGain

open Englib.Run Englib.Cert

/-- Checks `solar-gain` certificates. -/
def checkSolarGain : KindCheck := .simple fun contents => do
  let V ← verifySolarGainJson contents
  pure ("within",
    s!"  ({showShort (SolarGain.gain V.f V.gv V.A V.I)} W; ",
    ["instantaneous gain; the cooling load it causes lags behind it",
      "the irradiance on the window's plane at the hour checked"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "solar-gain", check := checkSolarGain }]

end Englib.Cert.Kinds.BuildingSolarGain
