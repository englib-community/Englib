/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.Cornering

/-!
# Cornering certificates (JSON)

A `cornering` certificate claims that a car takes a flat curve at a given speed without
sliding and without tipping (`Englib.Automotive.Cornering`):

```json
{ "kind": "cornering", "grip": {...}, "gravity": {...}, "radius": {...}, "speed": {...},
  "track": {...}, "centreHeight": {...} }
```

Units: no unit (tyre-road friction), m/s², m, m/s, m (distance between the wheels of an axle),
m (height of the centre of mass).

## Main definitions

* `Cert.CorneringLit`, `Cert.VerifiedCornering`, `Cert.verifyCorneringJson`.

## Main statements

* `Cert.VerifiedCornering.grips`: **the tyres hold**, at every lower speed and in every wider
  curve.
* `Cert.VerifiedCornering.upright`: **the car does not tip**, at every lower speed.

## Tags

certificate, JSON, cornering, skidding, rollover
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CorneringLit where
  /-- Must be `"cornering"`. -/
  kind : String
  /-- Tyre-road friction coefficient. -/
  grip : RatLit
  /-- Acceleration of gravity (m/s²). -/
  gravity : RatLit
  /-- Radius of the curve (m). -/
  radius : RatLit
  /-- Speed (m/s). -/
  speed : RatLit
  /-- Track width (m). -/
  track : RatLit
  /-- Height of the centre of mass (m). -/
  centreHeight : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data, the tyres hold and the car does not tip. -/
def CorneringCheck (μ g r v b h : ℚ) : Prop :=
  0 ≤ μ ∧ 0 ≤ g ∧ 0 ≤ r ∧ 0 ≤ h ∧ Cornering.Grips μ g r v ∧ Cornering.Upright g r b h v

instance (μ g r v b h : ℚ) : Decidable (CorneringCheck μ g r v b h) := by
  unfold CorneringCheck Cornering.Grips Cornering.Upright; infer_instance

/-- A verified `cornering` certificate. -/
structure VerifiedCornering where
  /-- Grip. -/
  μ : ℚ
  /-- Gravity (m/s²). -/
  g : ℚ
  /-- Radius (m). -/
  r : ℚ
  /-- Speed (m/s). -/
  v : ℚ
  /-- Track (m). -/
  b : ℚ
  /-- Height of the centre of mass (m). -/
  h : ℚ
  /-- **Proof** of the check. -/
  ok : CorneringCheck μ g r v b h

/-- **The tyres hold** at every speed `w` with `|w| ≤ |v|`, in every curve of radius at least
`r`. -/
theorem VerifiedCornering.grips (V : VerifiedCornering) {w r' : ℚ} (hw : w ^ 2 ≤ V.v ^ 2)
    (hr : V.r ≤ r') : Cornering.Grips V.μ V.g r' w := by
  obtain ⟨hμ, hg, -, -, hG, -⟩ := V.ok
  exact (show Cornering.Grips V.μ V.g V.r w from hw.trans hG).wider (mul_nonneg hμ hg) hr

/-- **The car does not tip** at every speed `w` with `|w| ≤ |v|`. -/
theorem VerifiedCornering.upright (V : VerifiedCornering) {w : ℚ} (hw : w ^ 2 ≤ V.v ^ 2) :
    Cornering.Upright V.g V.r V.b V.h w := by
  obtain ⟨-, -, -, hh, -, hU⟩ := V.ok
  exact (mul_le_mul_of_nonneg_right hw hh).trans hU

/-- Validate a raw `cornering` certificate. -/
def verifyCornering (c : CorneringLit) : Except String VerifiedCornering := do
  unless c.kind = "cornering" do throw s!"kind: expected \"cornering\", got \"{c.kind}\""
  checkVector "data" #[c.grip, c.gravity, c.radius, c.speed, c.track, c.centreHeight] 6
  let μ := c.grip.toRat
  let g := c.gravity.toRat
  let r := c.radius.toRat
  let v := c.speed.toRat
  let b := c.track.toRat
  let h := c.centreHeight.toRat
  if hc : CorneringCheck μ g r v b h then
    pure ⟨μ, g, r, v, b, h, hc⟩
  else
    unless decide (0 ≤ μ ∧ 0 ≤ g ∧ 0 ≤ r ∧ 0 ≤ h) do
      throw "grip, gravity, radius, centreHeight: must not be negative"
    unless decide (v ^ 2 ≤ μ * g * r) do
      throw s!"grip: the tyres slide; the curve holds the car only up to \
        {showShort (μ * g * r)} for the speed squared, against {showShort (v ^ 2)} \
        ({showShort (v * 36 / 10)} km/h). Slow down or widen the curve"
    throw s!"tipping: the car would tip before it slides (centre of mass {showShort h} m high \
      for a track of {showShort b} m): the speed squared may reach only \
      {showShort (g * r * (b / 2) / h)}, against {showShort (v ^ 2)}"

/-- Parse a JSON string and `verifyCornering` it. -/
def verifyCorneringJson (s : String) : Except String VerifiedCornering := do
  let j ← Json.parse s
  let c ← fromJson? (α := CorneringLit) j
  verifyCornering c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveCornering

open Englib.Run Englib.Cert

/-- Checks `cornering` certificates. -/
def checkCornering : KindCheck := .simple fun contents => do
  let V ← verifyCorneringJson contents
  pure ("holds-the-curve",
    s!"  ({showShort (V.v * 36 / 10)} km/h in a curve of {showShort V.r} m; ",
    ["flat curve, steady speed, rigid car: no springs, no bank, no wind",
      "the grip of the tyres on the road surface, wet or dry, from tests"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cornering", check := checkCornering }]

end Englib.Cert.Kinds.AutomotiveCornering
