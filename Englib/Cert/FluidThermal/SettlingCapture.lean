/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic

/-!
# Settling tank capture certificates (JSON)

A `settling-capture` certificate claims that a settling tank catches particles of a given size: a
particle sinking at Stokes' speed `v = ρ g d² / (18 μ)` reaches the floor (depth `H`) before the
water carries it out (length `L`, speed `u`) exactly when `u H / L ≤ v`
(`Englib.FluidThermal.Fluid.Settling`).

```json
{ "kind": "settling-capture", "extraDensity": {...}, "gravity": {...}, "viscosity": {...},
  "diameter": {...}, "depth": {...}, "length": {...}, "flowSpeed": {...} }
```

Units: SI (kg/m³ for the extra density, m/s², Pa·s, m, m/s).

## Main definitions

* `Cert.SettlingCaptureLit`, `Cert.VerifiedSettlingCapture`, `Cert.verifySettlingCaptureJson`.

## Main statements

* `Cert.VerifiedSettlingCapture.caught` (in `Englib.Cert.FluidThermal.SettlingCapture.Meaning`):
  **the particle is caught**.

## Tags

certificate, JSON, settling, Stokes' law, sedimentation tank
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SettlingCaptureLit where
  /-- Must be `"settling-capture"`. -/
  kind : String
  /-- Density of the particle less that of the water (kg/m³). -/
  extraDensity : RatLit
  /-- Acceleration of gravity (m/s²). -/
  gravity : RatLit
  /-- Viscosity of the water (Pa·s). -/
  viscosity : RatLit
  /-- Diameter of the particle (m). -/
  diameter : RatLit
  /-- Depth of the tank (m). -/
  depth : RatLit
  /-- Length of the tank (m). -/
  length : RatLit
  /-- Speed of the water along the tank (m/s). -/
  flowSpeed : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `u H / L ≤ ρ g d² / (18 μ)`. -/
def SettlingCaptureCheck (rho g mu d H L u : Rat) : Prop :=
  0 < mu ∧ 0 < d ∧ 0 < L ∧ 0 < u ∧ 0 < rho * g ∧ u * H / L ≤ rho * g * d ^ 2 / (18 * mu)

instance (rho g mu d H L u : Rat) : Decidable (SettlingCaptureCheck rho g mu d H L u) := by
  unfold SettlingCaptureCheck; infer_instance

/-- A verified `settling-capture` certificate. -/
structure VerifiedSettlingCapture where
  /-- Density of the particle less that of the water (kg/m³). -/
  rho : Rat
  /-- Acceleration of gravity (m/s²). -/
  g : Rat
  /-- Viscosity of the water (Pa·s). -/
  mu : Rat
  /-- Diameter of the particle (m). -/
  d : Rat
  /-- Depth of the tank (m). -/
  H : Rat
  /-- Length of the tank (m). -/
  L : Rat
  /-- Speed of the water along the tank (m/s). -/
  u : Rat
  /-- **Proof** of the check. -/
  ok : SettlingCaptureCheck rho g mu d H L u
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("depth", H)]

/-- Validate a raw `settling-capture` certificate. -/
def verifySettlingCapture (cert : SettlingCaptureLit) : Except String VerifiedSettlingCapture := do
  unless cert.kind = "settling-capture" do
    throw s!"kind: expected \"settling-capture\", got \"{cert.kind}\""
  checkVector "data" #[cert.extraDensity, cert.gravity, cert.viscosity, cert.diameter, cert.depth,
    cert.length, cert.flowSpeed] 7
  let rho := cert.extraDensity.toRat
  let g := cert.gravity.toRat
  let mu := cert.viscosity.toRat
  let d := cert.diameter.toRat
  let H := cert.depth.toRat
  let L := cert.length.toRat
  let u := cert.flowSpeed.toRat
  let hs ← possible? [("depth", H)]
  if hok : SettlingCaptureCheck rho g mu d H L u then
    pure ⟨rho, g, mu, d, H, L, u, hok, hs.down⟩
  else
    unless decide (0 < mu ∧ 0 < d ∧ 0 < L ∧ 0 < u) do
      throw "viscosity, diameter, length, flowSpeed: must be positive"
    unless decide (0 < rho * g) do throw "extraDensity: the particle must be denser than the water"
    throw s!"settling: the particle sinks at {showShort (rho * g * d ^ 2 / (18 * mu))} m/s, \
      slower than the {showShort (u * H / L)} m/s it needs to be caught"

/-- `verifySettlingCapture` of a certificate's JSON value. -/
def verifySettlingCaptureOfJson (j : Json) : Except String VerifiedSettlingCapture := do
  let cert ← fromJson? (α := SettlingCaptureLit) j
  verifySettlingCapture cert

/-- Parse a JSON string and `verifySettlingCapture` it. -/
def verifySettlingCaptureJson (s : String) : Except String VerifiedSettlingCapture := do
  let j ← Json.parse s
  verifySettlingCaptureOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalSettlingCapture

open Englib.Run Englib.Cert

/-- Checks `settling-capture` certificates. -/
def checkSettlingCapture : KindCheck := .json fun j => do
  let V ← verifySettlingCaptureOfJson j
  pure ("caught",
    s!"  (sinks at {showShort (V.rho * V.g * V.d ^ 2 / (18 * V.mu))} m/s; ",
    ["Stokes' law: small spheres, Reynolds number well below 1",
      "an ideal tank: even flow, no turbulence or short-circuiting, no scour"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "settling-capture", check := checkSettlingCapture }]

end Englib.Cert.Kinds.FluidThermalSettlingCapture
