/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic

/-!
# Sustainable harvest certificates (JSON)

A `sustainable-harvest` certificate claims that taking cells (or fish, or biomass) at a steady rate
`h` from a population with logistic growth can go on: `h` is at most the largest growth `r K / 4`,
reached at half the capacity (`Englib.IndustrialBiotech.Growth`). Above it the population always
shrinks (`Growth.harvest`).

```json
{ "kind": "sustainable-harvest", "rate": {...}, "capacity": {...}, "harvest": {...} }
```

Units: 1/time for `r`; one amount unit for the capacity; amount per time for `h`.

## Main definitions

* `Cert.HarvestLit`, `Cert.VerifiedHarvest`, `Cert.verifyHarvestJson`.

## Main statements

* `Cert.VerifiedHarvest.covered` (in `Englib.Cert.IndustrialBiotech.Harvest.Meaning`): **at half the
  capacity the growth covers the harvest**.

## Tags

certificate, JSON, logistic growth, maximum sustainable yield
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure HarvestLit where
  /-- Must be `"sustainable-harvest"`. -/
  kind : String
  /-- Growth rate `r`. -/
  rate : RatLit
  /-- Carrying capacity `K`. -/
  capacity : RatLit
  /-- Harvest rate. -/
  harvest : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `h ≤ r K / 4`. -/
def HarvestCheck (r k h : Rat) : Prop :=
  0 ≤ r ∧ 0 < k ∧ h ≤ r * k / 4

instance (r k h : Rat) : Decidable (HarvestCheck r k h) := by
  unfold HarvestCheck; infer_instance

/-- A verified `sustainable-harvest` certificate. -/
structure VerifiedHarvest where
  /-- Growth rate `r`. -/
  r : Rat
  /-- Carrying capacity `K`. -/
  k : Rat
  /-- Harvest rate. -/
  h : Rat
  /-- **Proof** of the check. -/
  ok : HarvestCheck r k h

/-- Validate a raw `sustainable-harvest` certificate. -/
def verifyHarvest (cert : HarvestLit) : Except String VerifiedHarvest := do
  unless cert.kind = "sustainable-harvest" do
    throw s!"kind: expected \"sustainable-harvest\", got \"{cert.kind}\""
  checkVector "data" #[cert.rate, cert.capacity, cert.harvest] 3
  let r := cert.rate.toRat
  let k := cert.capacity.toRat
  let h := cert.harvest.toRat
  if hok : HarvestCheck r k h then
    pure ⟨r, k, h, hok⟩
  else
    unless decide (0 ≤ r) do throw "rate: must not be negative"
    unless decide (0 < k) do throw "capacity: must be positive"
    throw s!"harvest: {showShort h}, above the largest growth {showShort (r * k / 4)}: the \
      population would always shrink"

/-- `verifyHarvest` of a certificate's JSON value. -/
def verifyHarvestOfJson (j : Json) : Except String VerifiedHarvest := do
  let cert ← fromJson? (α := HarvestLit) j
  verifyHarvest cert

/-- Parse a JSON string and `verifyHarvest` it. -/
def verifyHarvestJson (s : String) : Except String VerifiedHarvest := do
  let j ← Json.parse s
  verifyHarvestOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechHarvest

open Englib.Run Englib.Cert

/-- Checks `sustainable-harvest` certificates. -/
def checkHarvest : KindCheck := .json fun j => do
  let V ← verifyHarvestOfJson j
  pure ("sustainable",
    s!"  (largest growth {showShort (V.r * V.k / 4)}; ",
    ["logistic growth with fixed r and K",
      "a steady harvest; a population below half the capacity needs a lower one"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sustainable-harvest", check := checkHarvest }]

end Englib.Cert.Kinds.IndustrialBiotechHarvest
