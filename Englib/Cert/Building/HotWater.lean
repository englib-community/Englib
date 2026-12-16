/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.HotWater

/-!
# Hot water energy certificates (JSON)

A `hot-water` certificate claims that heating a mass of water uses at most an energy, and so does
any more efficient heater (`Englib.Building.HotWater`): `m c ΔT / η`.

```json
{ "kind": "hot-water", "mass": {...}, "heat": {...}, "rise": {...}, "efficiency": {...},
  "maxEnergy": {...} }
```

Units: kg, J/(kg·K), K, J (or consistent kWh units).

## Main definitions

* `Cert.HotWaterLit`, `Cert.VerifiedHotWater`, `Cert.verifyHotWaterJson`.

## Main statements

* `Cert.VerifiedHotWater.within`: **the heating uses at most the energy claimed**.

## Tags

certificate, JSON, domestic hot water, energy, efficiency
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure HotWaterLit where
  /-- Must be `"hot-water"`. -/
  kind : String
  /-- Water heated (kg). -/
  mass : RatLit
  /-- Specific heat (J/(kg·K)). -/
  heat : RatLit
  /-- Temperature rise (K). -/
  rise : RatLit
  /-- Heater efficiency. -/
  efficiency : RatLit
  /-- Largest energy claimed (J). -/
  maxEnergy : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `m c ΔT ≥ 0`, a positive efficiency and the energy at most the claim. -/
def HotWaterCheck (m c dT eta E : ℚ) : Prop :=
  0 ≤ m * c * dT ∧ 0 < eta ∧ HotWater.energy m c dT eta ≤ E

instance (m c dT eta E : ℚ) : Decidable (HotWaterCheck m c dT eta E) := by
  unfold HotWaterCheck; infer_instance

/-- A verified `hot-water` certificate. -/
structure VerifiedHotWater where
  /-- Water heated (kg). -/
  m : ℚ
  /-- Specific heat (J/(kg·K)). -/
  c : ℚ
  /-- Temperature rise (K). -/
  dT : ℚ
  /-- Heater efficiency. -/
  eta : ℚ
  /-- Largest energy claimed (J). -/
  E : ℚ
  /-- **Proof** of the check. -/
  ok : HotWaterCheck m c dT eta E

/-- **The heating uses at most the energy claimed**, and so with any more efficient heater. -/
theorem VerifiedHotWater.within (V : VerifiedHotWater) {η : ℚ} (h : V.eta ≤ η) :
    HotWater.energy V.m V.c V.dT η ≤ V.E :=
  (HotWater.energy_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2

/-- Validate a raw `hot-water` certificate. -/
def verifyHotWater (cert : HotWaterLit) : Except String VerifiedHotWater := do
  unless cert.kind = "hot-water" do
    throw s!"kind: expected \"hot-water\", got \"{cert.kind}\""
  checkVector "data" #[cert.mass, cert.heat, cert.rise, cert.efficiency, cert.maxEnergy] 5
  let m := cert.mass.toRat
  let c := cert.heat.toRat
  let dT := cert.rise.toRat
  let eta := cert.efficiency.toRat
  let E := cert.maxEnergy.toRat
  if hok : HotWaterCheck m c dT eta E then
    pure ⟨m, c, dT, eta, E, hok⟩
  else
    unless decide (0 ≤ m * c * dT) do throw "mass, heat, rise: their product must not be negative"
    unless decide (0 < eta) do throw "efficiency: must be positive"
    let got := HotWater.energy m c dT eta
    throw s!"energy: {showShort got} J, more than the {showShort E} J claimed{beyondText got E}"

/-- Parse a JSON string and `verifyHotWater` it. -/
def verifyHotWaterJson (s : String) : Except String VerifiedHotWater := do
  let j ← Json.parse s
  let cert ← fromJson? (α := HotWaterLit) j
  verifyHotWater cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingHotWater

open Englib.Run Englib.Cert

/-- Checks `hot-water` certificates. -/
def checkHotWater : KindCheck := .simple fun contents => do
  let V ← verifyHotWaterJson contents
  pure ("within",
    s!"  ({showShort (HotWater.energy V.m V.c V.dT V.eta)} J; ",
    ["storage and distribution losses are not counted",
      "the specific heat of water is an input: it changes slightly with temperature"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "hot-water", check := checkHotWater }]

end Englib.Cert.Kinds.BuildingHotWater
