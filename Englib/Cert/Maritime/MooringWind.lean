/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Mooring

/-!
# Mooring wind load certificates (JSON)

A `mooring-wind` certificate claims that wind pushes a moored ship with at most a force, and so in
any lighter wind (`Englib.Maritime.Mooring`): `C ρ A v² / 2`.

```json
{ "kind": "mooring-wind", "coefficient": {...}, "density": {...}, "area": {...}, "wind": {...},
  "capacity": {...} }
```

Units: kg/m³, m², m/s, N.

## Main definitions

* `Cert.MooringWindLit`, `Cert.VerifiedMooringWind`, `Cert.verifyMooringWindJson`.

## Main statements

* `Cert.VerifiedMooringWind.holds`: **the wind load is at most the capacity**.

## Tags

certificate, JSON, mooring, wind load, ocean engineering
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure MooringWindLit where
  /-- Must be `"mooring-wind"`. -/
  kind : String
  /-- Drag coefficient. -/
  coefficient : RatLit
  /-- Air density (kg/m³). -/
  density : RatLit
  /-- Windage area (m²). -/
  area : RatLit
  /-- Wind speed (m/s). -/
  wind : RatLit
  /-- Mooring capacity (N). -/
  capacity : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `C ρ A ≥ 0`, wind not negative, load at most the capacity. -/
def MooringWindCheck (Cd rho A v F : ℚ) : Prop :=
  0 ≤ Cd * rho * A ∧ 0 ≤ v ∧ Mooring.windLoad Cd rho A v ≤ F

instance (Cd rho A v F : ℚ) : Decidable (MooringWindCheck Cd rho A v F) := by
  unfold MooringWindCheck; infer_instance

/-- A verified `mooring-wind` certificate. -/
structure VerifiedMooringWind where
  /-- Drag coefficient. -/
  Cd : ℚ
  /-- Air density (kg/m³). -/
  rho : ℚ
  /-- Windage area (m²). -/
  A : ℚ
  /-- Wind speed (m/s). -/
  v : ℚ
  /-- Mooring capacity (N). -/
  F : ℚ
  /-- **Proof** of the check. -/
  ok : MooringWindCheck Cd rho A v F

/-- **The wind load is at most the capacity**, in this wind and any lighter one. -/
theorem VerifiedMooringWind.holds (V : VerifiedMooringWind) {v' : ℚ} (h0 : 0 ≤ v')
    (h : v' ≤ V.v) : Mooring.windLoad V.Cd V.rho V.A v' ≤ V.F :=
  (Mooring.windLoad_mono V.ok.1 h0 h).trans V.ok.2.2

/-- Validate a raw `mooring-wind` certificate. -/
def verifyMooringWind (cert : MooringWindLit) : Except String VerifiedMooringWind := do
  unless cert.kind = "mooring-wind" do
    throw s!"kind: expected \"mooring-wind\", got \"{cert.kind}\""
  checkVector "data" #[cert.coefficient, cert.density, cert.area, cert.wind, cert.capacity] 5
  let Cd := cert.coefficient.toRat
  let rho := cert.density.toRat
  let A := cert.area.toRat
  let v := cert.wind.toRat
  let F := cert.capacity.toRat
  if hok : MooringWindCheck Cd rho A v F then
    pure ⟨Cd, rho, A, v, F, hok⟩
  else
    unless decide (0 ≤ Cd * rho * A ∧ 0 ≤ v) do
      throw "coefficient, density, area, wind: must not be negative"
    throw s!"load: {showShort (Mooring.windLoad Cd rho A v)} N, above the capacity {showShort F} N"

/-- Parse a JSON string and `verifyMooringWind` it. -/
def verifyMooringWindJson (s : String) : Except String VerifiedMooringWind := do
  let j ← Json.parse s
  let cert ← fromJson? (α := MooringWindLit) j
  verifyMooringWind cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeMooringWind

open Englib.Run Englib.Cert

/-- Checks `mooring-wind` certificates. -/
def checkMooringWind : KindCheck := .simple fun contents => do
  let V ← verifyMooringWindJson contents
  pure ("holds",
    s!"  ({showShort (Mooring.windLoad V.Cd V.rho V.A V.v)} N; ",
    ["steady wind and one coefficient: gusts, current and waves add their own loads",
      "the capacity and safety factors come from the mooring design rules used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mooring-wind", check := checkMooringWind }]

end Englib.Cert.Kinds.MaritimeMooringWind
