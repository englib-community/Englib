/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Packing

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

* `Cert.VerifiedPackingDensity.bulk_mem`: **the bulk density is in the range and the void ratio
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
def PackingDensityCheck (rs n lo hi emax : ℚ) : Prop :=
  0 ≤ rs ∧ 0 ≤ n ∧ n < 1 ∧ lo ≤ Packing.bulk rs n ∧ Packing.bulk rs n ≤ hi ∧
    Packing.voidRatio n ≤ emax

instance (rs n lo hi emax : ℚ) : Decidable (PackingDensityCheck rs n lo hi emax) := by
  unfold PackingDensityCheck; infer_instance

/-- A verified `packing-density` certificate. -/
structure VerifiedPackingDensity where
  /-- Density of the solid particles (kg/m³). -/
  rs : ℚ
  /-- Porosity. -/
  n : ℚ
  /-- Smallest bulk density claimed (kg/m³). -/
  lo : ℚ
  /-- Largest bulk density claimed (kg/m³). -/
  hi : ℚ
  /-- Largest void ratio claimed. -/
  emax : ℚ
  /-- **Proof** of the check. -/
  ok : PackingDensityCheck rs n lo hi emax

/-- **The bulk density is in the range, never above the solid density, and the void ratio is at
most the claim**; porosity and void ratio describe the same packing. -/
theorem VerifiedPackingDensity.bulk_mem (V : VerifiedPackingDensity) :
    V.lo ≤ Packing.bulk V.rs V.n ∧ Packing.bulk V.rs V.n ≤ min V.hi V.rs ∧
      Packing.voidRatio V.n ≤ V.emax ∧
      Packing.voidRatio V.n / (1 + Packing.voidRatio V.n) = V.n := by
  obtain ⟨hs, hn, h1, hlo, hhi, he⟩ := V.ok
  exact ⟨hlo, le_min hhi (Packing.bulk_le hs hn), he, Packing.porosity_eq h1.ne⟩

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
    throw s!"packing: bulk density {showShort (Packing.bulk rs n)} kg/m³ (claimed \
      {showShort lo} to {showShort hi}), void ratio {showShort (Packing.voidRatio n)} \
      (claimed at most {showShort emax})"

/-- Parse a JSON string and `verifyPackingDensity` it. -/
def verifyPackingDensityJson (s : String) : Except String VerifiedPackingDensity := do
  let j ← Json.parse s
  let cert ← fromJson? (α := PackingDensityLit) j
  verifyPackingDensity cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringPackingDensity

open Englib.Run Englib.Cert

/-- Checks `packing-density` certificates. -/
def checkPackingDensity : KindCheck := .simple fun contents => do
  let V ← verifyPackingDensityJson contents
  pure ("packing-ok",
    s!"  (bulk {showShort (Packing.bulk V.rs V.n)} kg/m³; ",
    ["dry material: water in the pores adds to the bulk density",
      "porosity measured on the packing as placed, not as delivered"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "packing-density", check := checkPackingDensity }]

end Englib.Cert.Kinds.OtherEngineeringPackingDensity
