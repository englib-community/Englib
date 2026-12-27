/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.RainHarvest.Defs

/-!
# Rainwater harvesting certificates (JSON)

A `rain-harvest` certificate claims that a roof collects at least a demand of rainwater over a
period, and so does any larger roof (`Englib.Building.RainHarvest`): it collects `c A R`.

```json
{ "kind": "rain-harvest", "coefficient": {...}, "area": {...}, "rainfall": {...}, "demand": {...}
  }
```

Units: m², m of rain, m³.

## Main definitions

* `Cert.RainHarvestLit`, `Cert.VerifiedRainHarvest`, `Cert.verifyRainHarvestJson`.

## Main statements

* `Cert.VerifiedRainHarvest.meets` (in `Englib.Cert.Building.RainHarvest.Meaning`): **the roof
  collects at least the demand**.

## Tags

certificate, JSON, rainwater harvesting, roof, water supply
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RainHarvestLit where
  /-- Must be `"rain-harvest"`. -/
  kind : String
  /-- Runoff coefficient. -/
  coefficient : RatLit
  /-- Roof plan area (m²). -/
  area : RatLit
  /-- Rainfall over the period (m). -/
  rainfall : RatLit
  /-- Demand over the period (m³). -/
  demand : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `c R ≥ 0` and the water collected at least the demand. -/
def RainHarvestCheck (c A R D : Rat) : Prop :=
  0 ≤ c * R ∧ D ≤ RainHarvest.collectedQ c A R

instance (c A R D : Rat) : Decidable (RainHarvestCheck c A R D) := by
  unfold RainHarvestCheck; infer_instance

/-- A verified `rain-harvest` certificate. -/
structure VerifiedRainHarvest where
  /-- Runoff coefficient. -/
  c : Rat
  /-- Roof plan area (m²). -/
  A : Rat
  /-- Rainfall over the period (m). -/
  R : Rat
  /-- Demand over the period (m³). -/
  D : Rat
  /-- **Proof** of the check. -/
  ok : RainHarvestCheck c A R D
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("area", A), ("rainfall", R)] [("coefficient", c)]

/-- Validate a raw `rain-harvest` certificate. -/
def verifyRainHarvest (cert : RainHarvestLit) : Except String VerifiedRainHarvest := do
  unless cert.kind = "rain-harvest" do
    throw s!"kind: expected \"rain-harvest\", got \"{cert.kind}\""
  checkVector "data" #[cert.coefficient, cert.area, cert.rainfall, cert.demand] 4
  let c := cert.coefficient.toRat
  let A := cert.area.toRat
  let R := cert.rainfall.toRat
  let D := cert.demand.toRat
  let hs ← possible? [("area", A), ("rainfall", R)] [("coefficient", c)]
  if hok : RainHarvestCheck c A R D then
    pure ⟨c, A, R, D, hok, hs.down⟩
  else
    unless decide (0 ≤ c * R) do throw "coefficient, rainfall: their product must not be negative"
    throw s!"water: {showShort (RainHarvest.collectedQ c A R)} m³, less than the {showShort D} m³ \
      demand"

/-- `verifyRainHarvest` of a certificate's JSON value. -/
def verifyRainHarvestOfJson (j : Json) : Except String VerifiedRainHarvest := do
  let cert ← fromJson? (α := RainHarvestLit) j
  verifyRainHarvest cert

/-- Parse a JSON string and `verifyRainHarvest` it. -/
def verifyRainHarvestJson (s : String) : Except String VerifiedRainHarvest := do
  let j ← Json.parse s
  verifyRainHarvestOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingRainHarvest

open Englib.Run Englib.Cert

/-- Checks `rain-harvest` certificates. -/
def checkRainHarvest : KindCheck := .json fun j => do
  let V ← verifyRainHarvestOfJson j
  pure ("meets",
    s!"  ({showShort (RainHarvest.collectedQ V.c V.A V.R)} m³; ",
    ["totals over the period: a tank must also bridge the dry months, another check",
      "the rainfall from records for the site, and a coefficient for this roof"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "rain-harvest", check := checkRainHarvest }]

end Englib.Cert.Kinds.BuildingRainHarvest
