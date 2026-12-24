/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Packing.Defs

/-!
# Packing density certificates (JSON)

A `packing-density` certificate claims that a packed bed (grain, soil, powder, filter sand) of
porosity `n` has a bulk density and a void ratio in ranges (`Englib.OtherEngineering.Packing`): the
bulk density is `ρ_s (1 − n)` and the void ratio `n / (1 − n)`.

```json
{ "kind": "packing-density", "solidDensity": {...}, "porosity": {...}, "minBulk": {...},
  "maxBulk": {...}, "maxVoidRatio": {...} }
```

Units: kg/m³ for the densities; the porosity and void ratio have none.

## Main definitions

* `Cert.PackingDensityLit`, `Cert.VerifiedPackingDensity`, `Cert.verifyPackingDensityJson`.

## Main statements

* `Cert.VerifiedPackingDensity.bulk_mem` (in `Englib.Cert.OtherEngineering.PackingDensity.Meaning`):
  **the bulk density is in the range and the void ratio
  at most the claim**.

## Tags

certificate, JSON, porosity, void ratio, bulk density
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PackingDensityLit where
  /-- Must be `"packing-density"`. -/
  kind : String
  /-- Density of the solid particles (kg/m³). -/
  solidDensity : RatLit
  /-- Porosity. -/
  porosity : RatLit
  /-- Smallest bulk density claimed (kg/m³). -/
  minBulk : RatLit
  /-- Largest bulk density claimed (kg/m³). -/
  maxBulk : RatLit
  /-- Largest void ratio claimed. -/
  maxVoidRatio : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ n < 1`, the bulk density in `[lo, hi]` and the void ratio at most the claim. -/
def PackingDensityCheck (rs n lo hi emax : Rat) : Prop :=
  0 ≤ rs ∧ 0 ≤ n ∧ n < 1 ∧ lo ≤ Packing.bulkQ rs n ∧ Packing.bulkQ rs n ≤ hi ∧
    Packing.voidRatioQ n ≤ emax

instance (rs n lo hi emax : Rat) : Decidable (PackingDensityCheck rs n lo hi emax) := by
  unfold PackingDensityCheck; infer_instance

/-- A verified `packing-density` certificate. -/
structure VerifiedPackingDensity where
  /-- Density of the solid particles (kg/m³). -/
  rs : Rat
  /-- Porosity. -/
  n : Rat
  /-- Smallest bulk density claimed (kg/m³). -/
  lo : Rat
  /-- Largest bulk density claimed (kg/m³). -/
  hi : Rat
  /-- Largest void ratio claimed. -/
  emax : Rat
  /-- **Proof** of the check. -/
  ok : PackingDensityCheck rs n lo hi emax

/-- Validate a raw `packing-density` certificate. -/
def verifyPackingDensity (cert : PackingDensityLit) : Except String VerifiedPackingDensity := do
  unless cert.kind = "packing-density" do
    throw s!"kind: expected \"packing-density\", got \"{cert.kind}\""
  checkVector "data" #[cert.solidDensity, cert.porosity, cert.minBulk, cert.maxBulk,
    cert.maxVoidRatio] 5
  let rs := cert.solidDensity.toRat
  let n := cert.porosity.toRat
  let lo := cert.minBulk.toRat
  let hi := cert.maxBulk.toRat
  let emax := cert.maxVoidRatio.toRat
  if hok : PackingDensityCheck rs n lo hi emax then
    pure ⟨rs, n, lo, hi, emax, hok⟩
  else
    unless decide (0 ≤ rs) do throw "solidDensity: must not be negative"
    unless decide (0 ≤ n ∧ n < 1) do throw "porosity: must be at least 0 and below 1"
    throw s!"packing: bulk density {showShort (Packing.bulkQ rs n)} kg/m³ (claimed \
      {showShort lo} to {showShort hi}), void ratio {showShort (Packing.voidRatioQ n)} \
      (claimed at most {showShort emax})"

/-- `verifyPackingDensity` of a certificate's JSON value. -/
def verifyPackingDensityOfJson (j : Json) : Except String VerifiedPackingDensity := do
  let cert ← fromJson? (α := PackingDensityLit) j
  verifyPackingDensity cert

/-- Parse a JSON string and `verifyPackingDensity` it. -/
def verifyPackingDensityJson (s : String) : Except String VerifiedPackingDensity := do
  let j ← Json.parse s
  verifyPackingDensityOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringPackingDensity

open Englib.Run Englib.Cert

/-- Checks `packing-density` certificates. -/
def checkPackingDensity : KindCheck := .json fun j => do
  let V ← verifyPackingDensityOfJson j
  pure ("packing-ok",
    s!"  (bulk {showShort (Packing.bulkQ V.rs V.n)} kg/m³; ",
    ["dry material: water in the pores adds to the bulk density",
      "porosity measured on the packing as placed, not as delivered"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "packing-density", check := checkPackingDensity }]

end Englib.Cert.Kinds.OtherEngineeringPackingDensity
