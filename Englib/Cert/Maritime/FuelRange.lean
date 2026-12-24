/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Endurance.Defs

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

* `Cert.VerifiedFuelRange.reaches` (in `Englib.Cert.Maritime.FuelRange.Meaning`): **the ship goes at
  least the distance claimed**.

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
def FuelRangeCheck (v F c D : Rat) : Prop :=
  0 ≤ v * F ∧ 0 < c ∧ D ≤ Endurance.rangeQ v F c

instance (v F c D : Rat) : Decidable (FuelRangeCheck v F c D) := by
  unfold FuelRangeCheck; infer_instance

/-- A verified `fuel-range` certificate. -/
structure VerifiedFuelRange where
  /-- Speed (kn). -/
  v : Rat
  /-- Fuel carried (t). -/
  F : Rat
  /-- Consumption (t/h). -/
  c : Rat
  /-- Shortest range claimed (nmi). -/
  D : Rat
  /-- **Proof** of the check. -/
  ok : FuelRangeCheck v F c D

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
    throw s!"range: {showShort (Endurance.rangeQ v F c)} nmi, less than the {showShort D} claimed"

/-- `verifyFuelRange` of a certificate's JSON value. -/
def verifyFuelRangeOfJson (j : Json) : Except String VerifiedFuelRange := do
  let cert ← fromJson? (α := FuelRangeLit) j
  verifyFuelRange cert

/-- Parse a JSON string and `verifyFuelRange` it. -/
def verifyFuelRangeJson (s : String) : Except String VerifiedFuelRange := do
  let j ← Json.parse s
  verifyFuelRangeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeFuelRange

open Englib.Run Englib.Cert

/-- Checks `fuel-range` certificates. -/
def checkFuelRange : KindCheck := .json fun j => do
  let V ← verifyFuelRangeOfJson j
  pure ("reaches",
    s!"  ({showShort (Endurance.rangeQ V.v V.F V.c)} nmi; ",
    ["constant speed and consumption: weather and fouling shorten the range",
      "the reserve to keep comes from the operator's rules"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fuel-range", check := checkFuelRange }]

end Englib.Cert.Kinds.MaritimeFuelRange
