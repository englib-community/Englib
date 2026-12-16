/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Trig
public import Englib.Geomatic.Mercator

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
def MercatorScaleCheck (phi S : ℚ) : Prop :=
  |phi| < TrigBounds.piLo / 2 ∧ 0 < TrigBounds.cosLo phi ∧ 1 ≤ S * TrigBounds.cosLo phi

instance (phi S : ℚ) : Decidable (MercatorScaleCheck phi S) := by
  unfold MercatorScaleCheck; infer_instance

/-- A verified `mercator-scale` certificate. -/
structure VerifiedMercatorScale where
  /-- Latitude (rad). -/
  phi : ℚ
  /-- Largest scale factor claimed. -/
  S : ℚ
  /-- **Proof** of the check. -/
  ok : MercatorScaleCheck phi S

/-- **The scale factor is between 1 and the value claimed.** -/
theorem VerifiedMercatorScale.within (V : VerifiedMercatorScale) :
    1 ≤ Mercator.scale V.phi ∧ Mercator.scale V.phi ≤ V.S := by
  obtain ⟨hphi, hc, hS⟩ := V.ok
  have m := TrigBounds.mem_half hphi
  have l := TrigBounds.cosLo_le V.phi
  have hc' : (0 : ℝ) < (TrigBounds.cosLo V.phi : ℝ) := by exact_mod_cast hc
  have hS' : (1 : ℝ) ≤ (V.S : ℝ) * (TrigBounds.cosLo V.phi : ℝ) := by exact_mod_cast hS
  refine ⟨Mercator.one_le_scale m.1 m.2, ?_⟩
  have hcos : 0 < Real.cos V.phi := lt_of_lt_of_le hc' l
  have hSp : (0 : ℝ) ≤ V.S := by nlinarith
  unfold Mercator.scale
  rw [div_le_iff₀ hcos]
  nlinarith [mul_le_mul_of_nonneg_left l hSp]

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
    unless decide (|phi| < TrigBounds.piLo / 2) do throw "latitude: must be inside ±π/2"
    unless decide (0 < TrigBounds.cosLo phi) do throw "latitude: too close to a pole to bound"
    throw s!"scale: about {showShort (1 / TrigBounds.cosLo phi)}, above the {showShort S} claimed"

/-- Parse a JSON string and `verifyMercatorScale` it. -/
def verifyMercatorScaleJson (s : String) : Except String VerifiedMercatorScale := do
  let j ← Json.parse s
  let cert ← fromJson? (α := MercatorScaleLit) j
  verifyMercatorScale cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticMercatorScale

open Englib.Run Englib.Cert

/-- Checks `mercator-scale` certificates. -/
def checkMercatorScale : KindCheck := .simple fun contents => do
  let V ← verifyMercatorScaleJson contents
  pure ("within",
    s!"  (scale ≤ {showShort (1 / TrigBounds.cosLo V.phi)}; ",
    ["the spherical Mercator projection: the ellipsoidal one differs slightly",
      "the latitude in radians"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mercator-scale", check := checkMercatorScale }]

end Englib.Cert.Kinds.GeomaticMercatorScale
