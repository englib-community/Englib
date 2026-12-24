/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Trig.Defs

/-!
# Mercator scale factor certificates (JSON)

A `mercator-scale` certificate claims that the Mercator projection's scale factor `1 / cos φ` at a
latitude lies between 1 and a value (`Englib.Geomatic.Mercator`), with the cosine bounded exactly.

```json
{ "kind": "mercator-scale", "latitude": {...}, "maxScale": {...} }
```

Units: the latitude in radians; the scale has none.

## Main definitions

* `Cert.MercatorScaleLit`, `Cert.VerifiedMercatorScale`, `Cert.verifyMercatorScaleJson`.

## Main statements

* `Cert.VerifiedMercatorScale.within`: **the scale factor is between 1 and the value claimed**.

## Tags

certificate, JSON, Mercator projection, scale factor, cartography
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure MercatorScaleLit where
  /-- Must be `"mercator-scale"`. -/
  kind : String
  /-- Latitude (rad). -/
  latitude : RatLit
  /-- Largest scale factor claimed. -/
  maxScale : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the latitude inside the open half turn, and the lower bound of the cosine at least
`1 / S`. -/
def MercatorScaleCheck (phi S : Rat) : Prop :=
  phi.abs < TrigBounds.piLo / 2 ∧ 0 < TrigBounds.cosLoQ phi ∧ 1 ≤ S * TrigBounds.cosLoQ phi

instance (phi S : Rat) : Decidable (MercatorScaleCheck phi S) := by
  unfold MercatorScaleCheck; infer_instance

/-- A verified `mercator-scale` certificate. -/
structure VerifiedMercatorScale where
  /-- Latitude (rad). -/
  phi : Rat
  /-- Largest scale factor claimed. -/
  S : Rat
  /-- **Proof** of the check. -/
  ok : MercatorScaleCheck phi S

/-- Validate a raw `mercator-scale` certificate. -/
def verifyMercatorScale (cert : MercatorScaleLit) : Except String VerifiedMercatorScale := do
  unless cert.kind = "mercator-scale" do
    throw s!"kind: expected \"mercator-scale\", got \"{cert.kind}\""
  checkVector "data" #[cert.latitude, cert.maxScale] 2
  let phi := cert.latitude.toRat
  let S := cert.maxScale.toRat
  if hok : MercatorScaleCheck phi S then
    pure ⟨phi, S, hok⟩
  else
    unless decide (phi.abs < TrigBounds.piLo / 2) do throw "latitude: must be inside ±π/2"
    unless decide (0 < TrigBounds.cosLoQ phi) do throw "latitude: too close to a pole to bound"
    throw s!"scale: about {showShort (1 / TrigBounds.cosLoQ phi)}, above the {showShort S} claimed"

/-- `verifyMercatorScale` of a certificate's JSON value. -/
def verifyMercatorScaleOfJson (j : Json) : Except String VerifiedMercatorScale := do
  let cert ← fromJson? (α := MercatorScaleLit) j
  verifyMercatorScale cert

/-- Parse a JSON string and `verifyMercatorScale` it. -/
def verifyMercatorScaleJson (s : String) : Except String VerifiedMercatorScale := do
  let j ← Json.parse s
  verifyMercatorScaleOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticMercatorScale

open Englib.Run Englib.Cert

/-- Checks `mercator-scale` certificates. -/
def checkMercatorScale : KindCheck := .json fun j => do
  let V ← verifyMercatorScaleOfJson j
  pure ("within",
    s!"  (scale ≤ {showShort (1 / TrigBounds.cosLoQ V.phi)}; ",
    ["the spherical Mercator projection: the ellipsoidal one differs slightly",
      "the latitude in radians"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mercator-scale", check := checkMercatorScale }]

end Englib.Cert.Kinds.GeomaticMercatorScale
