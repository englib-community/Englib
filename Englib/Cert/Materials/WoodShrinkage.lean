/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.WoodMoisture.Defs

/-!
# Wood shrinkage certificates (JSON)

A `wood-shrinkage` certificate claims that a piece of wood drying from one moisture content to
another shrinks at most by a given amount, and so with any less drying
(`Englib.Materials.WoodMoisture`): wood shrinks only below the fibre saturation point `f`, in
proportion, by `D s (min(m, f) − min(m', f)) / f`.

```json
{ "kind": "wood-shrinkage", "size": {...}, "totalShrinkage": {...}, "fibreSaturation": {...},
  "moistureFrom": {...}, "moistureTo": {...}, "maxShrinkage": {...} }
```

Units: one length unit for the size and the shrinkage; moisture contents and the total shrinkage are
fractions.

## Main definitions

* `Cert.WoodShrinkageLit`, `Cert.VerifiedWoodShrinkage`, `Cert.verifyWoodShrinkageJson`.

## Main statements

* `Cert.VerifiedWoodShrinkage.shrink_le` (in `Englib.Cert.Materials.WoodShrinkage.Meaning`): **the
  wood shrinks at most by the claim**.

## Tags

certificate, JSON, wood, moisture content, shrinkage
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WoodShrinkageLit where
  /-- Must be `"wood-shrinkage"`. -/
  kind : String
  /-- Size across the grain. -/
  size : RatLit
  /-- Shrinkage from green to oven-dry, a fraction. -/
  totalShrinkage : RatLit
  /-- Fibre saturation point. -/
  fibreSaturation : RatLit
  /-- Moisture content before. -/
  moistureFrom : RatLit
  /-- Moisture content after. -/
  moistureTo : RatLit
  /-- Largest shrinkage claimed. -/
  maxShrinkage : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data, drying (`m' ≤ m`) and the shrinkage at most the claim. -/
def WoodShrinkageCheck (D s f m m2 Smax : Rat) : Prop :=
  0 ≤ D ∧ 0 ≤ s ∧ 0 < f ∧ m2 ≤ m ∧ WoodMoisture.shrinkQ D s f m m2 ≤ Smax

instance (D s f m m2 Smax : Rat) : Decidable (WoodShrinkageCheck D s f m m2 Smax) := by
  unfold WoodShrinkageCheck; infer_instance

/-- A verified `wood-shrinkage` certificate. -/
structure VerifiedWoodShrinkage where
  /-- Size across the grain. -/
  D : Rat
  /-- Shrinkage from green to oven-dry, a fraction. -/
  s : Rat
  /-- Fibre saturation point. -/
  f : Rat
  /-- Moisture content before. -/
  m : Rat
  /-- Moisture content after. -/
  m2 : Rat
  /-- Largest shrinkage claimed. -/
  Smax : Rat
  /-- **Proof** of the check. -/
  ok : WoodShrinkageCheck D s f m m2 Smax

/-- Validate a raw `wood-shrinkage` certificate. -/
def verifyWoodShrinkage (cert : WoodShrinkageLit) : Except String VerifiedWoodShrinkage := do
  unless cert.kind = "wood-shrinkage" do
    throw s!"kind: expected \"wood-shrinkage\", got \"{cert.kind}\""
  checkVector "data" #[cert.size, cert.totalShrinkage, cert.fibreSaturation, cert.moistureFrom,
    cert.moistureTo, cert.maxShrinkage] 6
  let D := cert.size.toRat
  let s := cert.totalShrinkage.toRat
  let f := cert.fibreSaturation.toRat
  let m := cert.moistureFrom.toRat
  let m2 := cert.moistureTo.toRat
  let Smax := cert.maxShrinkage.toRat
  if hok : WoodShrinkageCheck D s f m m2 Smax then
    pure ⟨D, s, f, m, m2, Smax, hok⟩
  else
    unless decide (0 ≤ D ∧ 0 ≤ s) do throw "size, totalShrinkage: must not be negative"
    unless decide (0 < f) do throw "fibreSaturation: must be positive"
    unless decide (m2 ≤ m) do throw "moistureTo: must not be above moistureFrom (drying)"
    let got := WoodMoisture.shrinkQ D s f m m2
    throw s!"shrinkage: {showShort got}, more than the {showShort Smax} claimed\
      {beyondText got Smax}"

/-- `verifyWoodShrinkage` of a certificate's JSON value. -/
def verifyWoodShrinkageOfJson (j : Json) : Except String VerifiedWoodShrinkage := do
  let cert ← fromJson? (α := WoodShrinkageLit) j
  verifyWoodShrinkage cert

/-- Parse a JSON string and `verifyWoodShrinkage` it. -/
def verifyWoodShrinkageJson (s : String) : Except String VerifiedWoodShrinkage := do
  let j ← Json.parse s
  verifyWoodShrinkageOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsWoodShrinkage

open Englib.Run Englib.Cert

/-- Checks `wood-shrinkage` certificates. -/
def checkWoodShrinkage : KindCheck := .json fun j => do
  let V ← verifyWoodShrinkageOfJson j
  pure ("shrinkage-ok",
    s!"  ({showShort (WoodMoisture.shrinkQ V.D V.s V.f V.m V.m2)}; ",
    ["shrinkage in proportion to moisture below the fibre saturation point",
      "the total shrinkage of this species and direction (radial or tangential)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "wood-shrinkage", check := checkWoodShrinkage }]

end Englib.Cert.Kinds.MaterialsWoodShrinkage
