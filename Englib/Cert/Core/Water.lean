/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Water.Defs

/-!
# Water and steam certificates (JSON)

A `water` certificate claims that a point is liquid water (region 1 of IAPWS-IF97) or steam
(region 2), and that the given enthalpy and volume agree with IAPWS-IF97 within a relative
tolerance.

```json
{ "kind": "water", "phase": "liquid", "pressure": {}, "temperature": {}, "enthalpy": {},
  "volume": {}, "tolerance": {} }
```

Units: MPa, K, kJ/kg, m³/kg. The tolerance is relative (`1/1000` is 0.1 %).

## Main definitions

* `Cert.WaterLit`, `Cert.VerifiedWater`, `Cert.verifyWaterJson`.
* `Cert.fourthRoot`: rational bounds of `p ^ (1/4)`, found by halving. They are only hints: the
  checks of `Core.Water` decide.

## Main statements

* `Cert.VerifiedWater.liquid`, `Cert.VerifiedWater.steam`: the point is in its region.
* `Cert.VerifiedWater.enthalpy_close`, `Cert.VerifiedWater.volume_close`: what is proved about
  the values.

## Implementation notes

Points too close to the saturation line to be separated with 60 halvings are refused: give a
point clearly inside its region.

## Tags

certificate, JSON, water, steam, IAPWS-IF97
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WaterLit where
  /-- Must be `"water"`. -/
  kind : String
  /-- `"liquid"` or `"steam"`. -/
  phase : String
  /-- Pressure, MPa. -/
  pressure : RatLit
  /-- Temperature, K. -/
  temperature : RatLit
  /-- Claimed specific enthalpy, kJ/kg. -/
  enthalpy : RatLit
  /-- Claimed specific volume, m³/kg. -/
  volume : RatLit
  /-- Relative tolerance. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- Enthalpy by IAPWS-IF97 for the given phase (region 1 or 2). -/
def waterEnthalpy (liquid : Bool) (p T : Rat) : Rat :=
  if liquid then IF97.rawEnthalpy1 p T else IF97.rawEnthalpy2 p T

/-- Volume by IAPWS-IF97 for the given phase (region 1 or 2). -/
def waterVolume (liquid : Bool) (p T : Rat) : Rat :=
  if liquid then IF97.rawVolume1 p T else IF97.rawVolume2 p T

/-- A verified water certificate. -/
structure VerifiedWater where
  /-- Liquid (`true`) or steam. -/
  liquid : Bool
  /-- Pressure, MPa. -/
  p : Rat
  /-- Temperature, K. -/
  T : Rat
  /-- Claimed enthalpy. -/
  h : Rat
  /-- Claimed volume. -/
  v : Rat
  /-- Relative tolerance. -/
  tol : Rat
  /-- Bound on `p ^ (1/4)` used by the check of the region (below it for liquid water, above it
  for steam). -/
  b : Rat
  /-- **Proof** of the check of the region. -/
  region : (liquid = true → IF97.Liquid.Check p T b) ∧ (liquid = false → IF97.Steam.Check p T b)
  /-- **Proof** that the values agree. -/
  close : (h - waterEnthalpy liquid p T).abs ≤ tol * (waterEnthalpy liquid p T).abs ∧
    (v - waterVolume liquid p T).abs ≤ tol * (waterVolume liquid p T).abs

/-- Bounds `(lo, hi)` of `p ^ (1/4)`, by `n` halvings (for `p ≥ 0`). -/
def fourthRoot (p : Rat) : Nat → Rat × Rat
  | 0 => (0, max 1 p)
  | n + 1 =>
    let (lo, hi) := fourthRoot p n
    let mid := (lo + hi) / 2
    if mid ^ 4 ≤ p then (mid, hi) else (lo, mid)

/-- Validate a raw `water` certificate. -/
def verifyWater (c : WaterLit) : Except String VerifiedWater := do
  unless c.kind = "water" do throw s!"kind: expected \"water\", got \"{c.kind}\""
  checkVector "data" #[c.pressure, c.temperature, c.enthalpy, c.volume, c.tolerance] 5
  let p := c.pressure.toRat
  let T := c.temperature.toRat
  let h := c.enthalpy.toRat
  let v := c.volume.toRat
  let tol := c.tolerance.toRat
  let (lo, hi) := fourthRoot p 60
  let liquid ← match c.phase with
    | "liquid" => pure true
    | "steam" => pure false
    | s => throw s!"phase: expected \"liquid\" or \"steam\", got \"{s}\""
  let H := waterEnthalpy liquid p T
  let W := waterVolume liquid p T
  let values : Except String
      (PLift ((h - H).abs ≤ tol * H.abs ∧ (v - W).abs ≤ tol * W.abs)) :=
    if hk : (h - H).abs ≤ tol * H.abs ∧ (v - W).abs ≤ tol * W.abs then pure ⟨hk⟩
    else if decide ((h - H).abs ≤ tol * H.abs) then
      throw s!"volume: IAPWS-IF97 gives about {(W * 10 ^ 9).floor} × 10⁻⁹ m³/kg, not within \
        the tolerance"
    else throw s!"enthalpy: IAPWS-IF97 gives between {H.floor} and {H.ceil} kJ/kg, not within \
      the tolerance"
  if hl : liquid = true then
    if hc : IF97.Liquid.Check p T lo then
      let ⟨hk⟩ ← values
      pure ⟨liquid, p, T, h, v, tol, lo, ⟨fun _ => hc, fun h' => absurd h' (by simp [hl])⟩, hk⟩
    else throw "not liquid water of region 1 (273.15 to 623.15 K, up to 100 MPa, \
      above the saturation pressure)"
  else
    if hc : IF97.Steam.Check p T hi then
      let ⟨hk⟩ ← values
      pure ⟨liquid, p, T, h, v, tol, hi, ⟨fun h' => absurd h' hl, fun _ => hc⟩, hk⟩
    else throw "not steam of region 2 (273.15 to 1073.15 K, up to 100 MPa, below the \
      saturation pressure or the boundary B23)"

/-- `verifyWater` of a certificate's JSON value. -/
def verifyWaterOfJson (j : Json) : Except String VerifiedWater := do
  let c ← fromJson? (α := WaterLit) j
  verifyWater c

/-- Parse a JSON string and `verifyWater` it. -/
def verifyWaterJson (s : String) : Except String VerifiedWater := do
  let j ← Json.parse s
  verifyWaterOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreWater

open Englib.Run Englib.Cert

/-- Checks `water` certificates. -/
def checkWater : KindCheck := .json fun j => do
  let V ← verifyWaterOfJson j
  pure ("iapws-if97",
    s!"  ({if V.liquid then "liquid" else "steam"} at {V.p} MPa, {V.T} K; ",
    ["the measured pressure and temperature"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "water", check := checkWater }]

end Englib.Cert.Kinds.CoreWater
