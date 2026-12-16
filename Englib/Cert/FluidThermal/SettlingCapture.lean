/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.FluidThermal.Fluid.Settling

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

* `Cert.VerifiedSettlingCapture.caught`: **the particle is caught**.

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
def SettlingCaptureCheck (rho g mu d H L u : ℚ) : Prop :=
  0 < mu ∧ 0 < d ∧ 0 < L ∧ 0 < u ∧ 0 < rho * g ∧ u * H / L ≤ rho * g * d ^ 2 / (18 * mu)

instance (rho g mu d H L u : ℚ) : Decidable (SettlingCaptureCheck rho g mu d H L u) := by
  unfold SettlingCaptureCheck; infer_instance

/-- A verified `settling-capture` certificate. -/
structure VerifiedSettlingCapture where
  /-- Density of the particle less that of the water (kg/m³). -/
  rho : ℚ
  /-- Acceleration of gravity (m/s²). -/
  g : ℚ
  /-- Viscosity of the water (Pa·s). -/
  mu : ℚ
  /-- Diameter of the particle (m). -/
  d : ℚ
  /-- Depth of the tank (m). -/
  H : ℚ
  /-- Length of the tank (m). -/
  L : ℚ
  /-- Speed of the water along the tank (m/s). -/
  u : ℚ
  /-- **Proof** of the check. -/
  ok : SettlingCaptureCheck rho g mu d H L u

/-- **The particle is caught**: whatever speed balances its weight and drag, it reaches the floor
before the end of the tank. -/
theorem VerifiedSettlingCapture.caught (V : VerifiedSettlingCapture) {v : ℚ}
    (h : Settling.IsSteady V.rho V.g V.mu V.d v) : V.H / v ≤ V.L / V.u := by
  obtain ⟨hm, hd, hL, hu, hg, hc⟩ := V.ok
  have hv := h.speed hm hd
  have hv0 : 0 < v := by rw [hv]; positivity
  rw [Settling.caught hL hu hv0, hv]
  exact hc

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
  if hok : SettlingCaptureCheck rho g mu d H L u then
    pure ⟨rho, g, mu, d, H, L, u, hok⟩
  else
    unless decide (0 < mu ∧ 0 < d ∧ 0 < L ∧ 0 < u) do
      throw "viscosity, diameter, length, flowSpeed: must be positive"
    unless decide (0 < rho * g) do throw "extraDensity: the particle must be denser than the water"
    throw s!"settling: the particle sinks at {showShort (rho * g * d ^ 2 / (18 * mu))} m/s, \
      slower than the {showShort (u * H / L)} m/s it needs to be caught"

/-- Parse a JSON string and `verifySettlingCapture` it. -/
def verifySettlingCaptureJson (s : String) : Except String VerifiedSettlingCapture := do
  let j ← Json.parse s
  let cert ← fromJson? (α := SettlingCaptureLit) j
  verifySettlingCapture cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalSettlingCapture

open Englib.Run Englib.Cert

/-- Checks `settling-capture` certificates. -/
def checkSettlingCapture : KindCheck := .simple fun contents => do
  let V ← verifySettlingCaptureJson contents
  pure ("caught",
    s!"  (sinks at {showShort (V.rho * V.g * V.d ^ 2 / (18 * V.mu))} m/s; ",
    ["Stokes' law: small spheres, Reynolds number well below 1",
      "an ideal tank: even flow, no turbulence or short-circuiting, no scour"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "settling-capture", check := checkSettlingCapture }]

end Englib.Cert.Kinds.FluidThermalSettlingCapture
