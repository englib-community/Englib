/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.BoxModel.Defs

/-!
# Urban air box model certificates (JSON)

A `box-model` certificate claims that the air over a city stays at most at a concentration, and so
with any deeper mixed layer (`Englib.Environmental.BoxModel`): `Cb + q L / (u H)`.

```json
{ "kind": "box-model", "background": {...}, "flux": {...}, "length": {...}, "wind": {...},
  "mixingHeight": {...}, "maxConcentration": {...} }
```

Units: g/m³, g/(m²·s), m, m/s.

## Main definitions

* `Cert.BoxModelLit`, `Cert.VerifiedBoxModel`, `Cert.verifyBoxModelJson`.

## Main statements

* `Cert.VerifiedBoxModel.within` (in `Englib.Cert.Environmental.BoxModel.Meaning`): **the air stays
  at most at the concentration claimed**.

## Tags

certificate, JSON, box model, air quality, mixing height
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BoxModelLit where
  /-- Must be `"box-model"`. -/
  kind : String
  /-- Background concentration. -/
  background : RatLit
  /-- Emission flux per area. -/
  flux : RatLit
  /-- City length along the wind (m). -/
  length : RatLit
  /-- Wind speed (m/s). -/
  wind : RatLit
  /-- Mixing height (m). -/
  mixingHeight : RatLit
  /-- Largest concentration claimed. -/
  maxConcentration : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `q L ≥ 0`, positive wind and height, and the concentration at most the claim. -/
def BoxModelCheck (Cb q L u H C : Rat) : Prop :=
  0 ≤ q * L ∧ 0 < u ∧ 0 < H ∧ BoxModel.concentrationQ Cb q L u H ≤ C

instance (Cb q L u H C : Rat) : Decidable (BoxModelCheck Cb q L u H C) := by
  unfold BoxModelCheck; infer_instance

/-- A verified `box-model` certificate. -/
structure VerifiedBoxModel where
  /-- Background concentration. -/
  Cb : Rat
  /-- Emission flux per area. -/
  q : Rat
  /-- City length along the wind (m). -/
  L : Rat
  /-- Wind speed (m/s). -/
  u : Rat
  /-- Mixing height (m). -/
  H : Rat
  /-- Largest concentration claimed. -/
  C : Rat
  /-- **Proof** of the check. -/
  ok : BoxModelCheck Cb q L u H C
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("background", Cb)]

/-- Validate a raw `box-model` certificate. -/
def verifyBoxModel (cert : BoxModelLit) : Except String VerifiedBoxModel := do
  unless cert.kind = "box-model" do
    throw s!"kind: expected \"box-model\", got \"{cert.kind}\""
  checkVector "data" #[cert.background, cert.flux, cert.length, cert.wind, cert.mixingHeight,
    cert.maxConcentration] 6
  let Cb := cert.background.toRat
  let q := cert.flux.toRat
  let L := cert.length.toRat
  let u := cert.wind.toRat
  let H := cert.mixingHeight.toRat
  let C := cert.maxConcentration.toRat
  let hs ← possible? [("background", Cb)]
  if hok : BoxModelCheck Cb q L u H C then
    pure ⟨Cb, q, L, u, H, C, hok, hs.down⟩
  else
    unless decide (0 ≤ q * L) do throw "flux, length: their product must not be negative"
    unless decide (0 < u ∧ 0 < H) do throw "wind, mixingHeight: must be positive"
    let got := BoxModel.concentrationQ Cb q L u H
    throw s!"concentration: {showShort got}, above the {showShort C} claimed{beyondText got C}"

/-- `verifyBoxModel` of a certificate's JSON value. -/
def verifyBoxModelOfJson (j : Json) : Except String VerifiedBoxModel := do
  let cert ← fromJson? (α := BoxModelLit) j
  verifyBoxModel cert

/-- Parse a JSON string and `verifyBoxModel` it. -/
def verifyBoxModelJson (s : String) : Except String VerifiedBoxModel := do
  let j ← Json.parse s
  verifyBoxModelOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBoxModel

open Englib.Run Englib.Cert

/-- Checks `box-model` certificates. -/
def checkBoxModel : KindCheck := .json fun j => do
  let V ← verifyBoxModelOfJson j
  pure ("within",
    s!"  ({showShort (BoxModel.concentrationQ V.Cb V.q V.L V.u V.H)}; ",
    ["one well-mixed box: concentrations near sources are much higher",
      "the limit compared with comes from the air quality standard that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "box-model", check := checkBoxModel }]

end Englib.Cert.Kinds.EnvironmentalBoxModel
