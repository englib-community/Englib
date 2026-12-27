/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.SolarGain.Defs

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

* `Cert.VerifiedSolarGain.within` (in `Englib.Cert.Building.SolarGain.Meaning`): **the window lets
  in at most the gain claimed**.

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
def SolarGainCheck (f gv A I Q : Rat) : Prop :=
  0 ≤ gv * A * I ∧ SolarGain.gainQ f gv A I ≤ Q

instance (f gv A I Q : Rat) : Decidable (SolarGainCheck f gv A I Q) := by
  unfold SolarGainCheck; infer_instance

/-- A verified `solar-gain` certificate. -/
structure VerifiedSolarGain where
  /-- Shading factor (1 without shading). -/
  f : Rat
  /-- Total solar energy transmittance. -/
  gv : Rat
  /-- Window area (m²). -/
  A : Rat
  /-- Irradiance on the window (W/m²). -/
  I : Rat
  /-- Largest gain claimed (W). -/
  Q : Rat
  /-- **Proof** of the check. -/
  ok : SolarGainCheck f gv A I Q
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("shading", f)]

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
  let hs ← possible? [("shading", f)]
  if hok : SolarGainCheck f gv A I Q then
    pure ⟨f, gv, A, I, Q, hok, hs.down⟩
  else
    unless decide (0 ≤ gv * A * I) do
      throw "transmittance, area, irradiance: their product must not be negative"
    let got := SolarGain.gainQ f gv A I
    throw s!"gain: {showShort got} W, more than the {showShort Q} W claimed{beyondText got Q}"

/-- `verifySolarGain` of a certificate's JSON value. -/
def verifySolarGainOfJson (j : Json) : Except String VerifiedSolarGain := do
  let cert ← fromJson? (α := SolarGainLit) j
  verifySolarGain cert

/-- Parse a JSON string and `verifySolarGain` it. -/
def verifySolarGainJson (s : String) : Except String VerifiedSolarGain := do
  let j ← Json.parse s
  verifySolarGainOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingSolarGain

open Englib.Run Englib.Cert

/-- Checks `solar-gain` certificates. -/
def checkSolarGain : KindCheck := .json fun j => do
  let V ← verifySolarGainOfJson j
  pure ("within",
    s!"  ({showShort (SolarGain.gainQ V.f V.gv V.A V.I)} W; ",
    ["instantaneous gain; the cooling load it causes lags behind it",
      "the irradiance on the window's plane at the hour checked"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "solar-gain", check := checkSolarGain }]

end Englib.Cert.Kinds.BuildingSolarGain
