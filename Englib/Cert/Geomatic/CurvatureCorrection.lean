/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Curvature.Defs

/-!
# Levelling curvature correction certificates (JSON)

A `curvature-correction` certificate claims that the curvature and refraction correction of a level
sight is at most a value, and so for any shorter sight (`Englib.Geomatic.Curvature`): `(1 − k) d² /
(2 R)`.

```json
{ "kind": "curvature-correction", "refraction": {...}, "distance": {...}, "radius": {...},
  "maxCorrection": {...} }
```

Units: m.

## Main definitions

* `Cert.CurvatureCorrectionLit`, `Cert.VerifiedCurvatureCorrection`,
  `Cert.verifyCurvatureCorrectionJson`.

## Main statements

* `Cert.VerifiedCurvatureCorrection.within` (in `Englib.Cert.Geomatic.CurvatureCorrection.Meaning`):
  **the correction is at most the value claimed**.

## Tags

certificate, JSON, levelling, curvature, refraction
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CurvatureCorrectionLit where
  /-- Must be `"curvature-correction"`. -/
  kind : String
  /-- Refraction coefficient. -/
  refraction : RatLit
  /-- Sight length (m). -/
  distance : RatLit
  /-- Earth radius (m). -/
  radius : RatLit
  /-- Largest correction claimed (m). -/
  maxCorrection : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `k ≤ 1`, positive radius, sight not negative, correction at most the claim. -/
def CurvatureCorrectionCheck (kr d R c : Rat) : Prop :=
  kr ≤ 1 ∧ 0 < R ∧ 0 ≤ d ∧ Curvature.correctionQ kr d R ≤ c

instance (kr d R c : Rat) : Decidable (CurvatureCorrectionCheck kr d R c) := by
  unfold CurvatureCorrectionCheck; infer_instance

/-- A verified `curvature-correction` certificate. -/
structure VerifiedCurvatureCorrection where
  /-- Refraction coefficient. -/
  kr : Rat
  /-- Sight length (m). -/
  d : Rat
  /-- Earth radius (m). -/
  R : Rat
  /-- Largest correction claimed (m). -/
  c : Rat
  /-- **Proof** of the check. -/
  ok : CurvatureCorrectionCheck kr d R c

/-- Validate a raw `curvature-correction` certificate. -/
def verifyCurvatureCorrection (cert : CurvatureCorrectionLit) :
    Except String VerifiedCurvatureCorrection := do
  unless cert.kind = "curvature-correction" do
    throw s!"kind: expected \"curvature-correction\", got \"{cert.kind}\""
  checkVector "data" #[cert.refraction, cert.distance, cert.radius, cert.maxCorrection] 4
  let kr := cert.refraction.toRat
  let d := cert.distance.toRat
  let R := cert.radius.toRat
  let c := cert.maxCorrection.toRat
  if hok : CurvatureCorrectionCheck kr d R c then
    pure ⟨kr, d, R, c, hok⟩
  else
    unless decide (kr ≤ 1) do throw "refraction: at most 1"
    unless decide (0 < R ∧ 0 ≤ d) do throw "radius, distance: must be positive"
    throw s!"correction: {showShort (Curvature.correctionQ kr d R)} m, above the {showShort c} m \
      claimed. Shorter sights reduce it"

/-- `verifyCurvatureCorrection` of a certificate's JSON value. -/
def verifyCurvatureCorrectionOfJson (j : Json) : Except String VerifiedCurvatureCorrection := do
  let cert ← fromJson? (α := CurvatureCorrectionLit) j
  verifyCurvatureCorrection cert

/-- Parse a JSON string and `verifyCurvatureCorrection` it. -/
def verifyCurvatureCorrectionJson (s : String) : Except String VerifiedCurvatureCorrection := do
  let j ← Json.parse s
  verifyCurvatureCorrectionOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticCurvatureCorrection

open Englib.Run Englib.Cert

/-- Checks `curvature-correction` certificates. -/
def checkCurvatureCorrection : KindCheck := .json fun j => do
  let V ← verifyCurvatureCorrectionOfJson j
  pure ("within",
    s!"  ({showShort (Curvature.correctionQ V.kr V.d V.R)} m; ",
    ["a spherical Earth and small angles",
      "the refraction coefficient changes with the weather"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "curvature-correction", check := checkCurvatureCorrection }]

end Englib.Cert.Kinds.GeomaticCurvatureCorrection
