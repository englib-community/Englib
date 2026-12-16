/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Endurance

/-!
# Fuel range certificates (JSON)

A `fuel-range` certificate claims that a ship goes at least a distance on its fuel, and so with any
lower consumption (`Englib.Maritime.Endurance`): `v F / c`.

```json
{ "kind": "fuel-range", "speed": {...}, "fuel": {...}, "consumption": {...}, "minRange": {...} }
```

Units: kn, t, t/h, nmi.

## Main definitions

* `Cert.FuelRangeLit`, `Cert.VerifiedFuelRange`, `Cert.verifyFuelRangeJson`.

## Main statements

* `Cert.VerifiedFuelRange.reaches`: **the ship goes at least the distance claimed**.

## Tags

certificate, JSON, endurance, fuel, voyage planning
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FuelRangeLit where
  /-- Must be `"fuel-range"`. -/
  kind : String
  /-- Speed (kn). -/
  speed : RatLit
  /-- Fuel carried (t). -/
  fuel : RatLit
  /-- Consumption (t/h). -/
  consumption : RatLit
  /-- Shortest range claimed (nmi). -/
  minRange : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `v F ≥ 0`, positive consumption, range at least the claim. -/
def FuelRangeCheck (v F c D : ℚ) : Prop :=
  0 ≤ v * F ∧ 0 < c ∧ D ≤ Endurance.range v F c

instance (v F c D : ℚ) : Decidable (FuelRangeCheck v F c D) := by
  unfold FuelRangeCheck; infer_instance

/-- A verified `fuel-range` certificate. -/
structure VerifiedFuelRange where
  /-- Speed (kn). -/
  v : ℚ
  /-- Fuel carried (t). -/
  F : ℚ
  /-- Consumption (t/h). -/
  c : ℚ
  /-- Shortest range claimed (nmi). -/
  D : ℚ
  /-- **Proof** of the check. -/
  ok : FuelRangeCheck v F c D

/-- **The ship goes at least the distance claimed**, and so burning less. -/
theorem VerifiedFuelRange.reaches (V : VerifiedFuelRange) {c' : ℚ} (h0 : 0 < c') (h : c' ≤ V.c) :
    V.D ≤ Endurance.range V.v V.F c' :=
  V.ok.2.2.trans (Endurance.range_anti V.ok.1 h0 h)

/-- Validate a raw `fuel-range` certificate. -/
def verifyFuelRange (cert : FuelRangeLit) : Except String VerifiedFuelRange := do
  unless cert.kind = "fuel-range" do
    throw s!"kind: expected \"fuel-range\", got \"{cert.kind}\""
  checkVector "data" #[cert.speed, cert.fuel, cert.consumption, cert.minRange] 4
  let v := cert.speed.toRat
  let F := cert.fuel.toRat
  let c := cert.consumption.toRat
  let D := cert.minRange.toRat
  if hok : FuelRangeCheck v F c D then
    pure ⟨v, F, c, D, hok⟩
  else
    unless decide (0 ≤ v * F) do throw "speed, fuel: must not be negative"
    unless decide (0 < c) do throw "consumption: must be positive"
    throw s!"range: {showShort (Endurance.range v F c)} nmi, less than the {showShort D} claimed"

/-- Parse a JSON string and `verifyFuelRange` it. -/
def verifyFuelRangeJson (s : String) : Except String VerifiedFuelRange := do
  let j ← Json.parse s
  let cert ← fromJson? (α := FuelRangeLit) j
  verifyFuelRange cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeFuelRange

open Englib.Run Englib.Cert

/-- Checks `fuel-range` certificates. -/
def checkFuelRange : KindCheck := .simple fun contents => do
  let V ← verifyFuelRangeJson contents
  pure ("reaches",
    s!"  ({showShort (Endurance.range V.v V.F V.c)} nmi; ",
    ["constant speed and consumption: weather and fouling shorten the range",
      "the reserve to keep comes from the operator's rules"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fuel-range", check := checkFuelRange }]

end Englib.Cert.Kinds.MaritimeFuelRange
