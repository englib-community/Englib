/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Lithography

/-!
# Lithography resolution certificates (JSON)

A `lithography-resolution` certificate claims that an exposure tool prints a feature size and keeps
at least a depth of focus (`Englib.Manufacturing.Lithography`): the resolution is `k₁ λ / NA` and
the depth of focus `k₂ λ / NA²`.

```json
{ "kind": "lithography-resolution", "k1": {...}, "k2": {...}, "wavelength": {...}, "aperture":
  {...}, "feature": {...}, "minFocus": {...} }
```

Units: nm.

## Main definitions

* `Cert.LithographyResolutionLit`, `Cert.VerifiedLithographyResolution`,
  `Cert.verifyLithographyResolutionJson`.

## Main statements

* `Cert.VerifiedLithographyResolution.prints`: **the feature prints with the depth of focus
  claimed**.

## Tags

certificate, JSON, lithography, resolution, depth of focus
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LithographyResolutionLit where
  /-- Must be `"lithography-resolution"`. -/
  kind : String
  /-- Process factor k₁. -/
  k1 : RatLit
  /-- Process factor k₂. -/
  k2 : RatLit
  /-- Wavelength (nm). -/
  wavelength : RatLit
  /-- Numerical aperture. -/
  aperture : RatLit
  /-- Feature size to print (nm). -/
  feature : RatLit
  /-- Smallest depth of focus claimed (nm). -/
  minFocus : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive aperture, the resolution at most the feature and the depth at least the
claim. -/
def LithographyResolutionCheck (k1 k2 w NA F D : ℚ) : Prop :=
  0 ≤ k1 ∧ 0 < NA ∧ Lithography.resolution k1 w NA ≤ F ∧ D ≤ Lithography.depthOfFocus k2 w NA

instance (k1 k2 w NA F D : ℚ) : Decidable (LithographyResolutionCheck k1 k2 w NA F D) := by
  unfold LithographyResolutionCheck; infer_instance

/-- A verified `lithography-resolution` certificate. -/
structure VerifiedLithographyResolution where
  /-- Process factor k₁. -/
  k1 : ℚ
  /-- Process factor k₂. -/
  k2 : ℚ
  /-- Wavelength (nm). -/
  w : ℚ
  /-- Numerical aperture. -/
  NA : ℚ
  /-- Feature size to print (nm). -/
  F : ℚ
  /-- Smallest depth of focus claimed (nm). -/
  D : ℚ
  /-- **Proof** of the check. -/
  ok : LithographyResolutionCheck k1 k2 w NA F D

/-- **The feature prints with the depth of focus claimed**, and any shorter wavelength resolves
it. -/
theorem VerifiedLithographyResolution.prints (V : VerifiedLithographyResolution) {w' : ℚ}
    (h : w' ≤ V.w) :
    Lithography.resolution V.k1 w' V.NA ≤ V.F ∧ V.D ≤ Lithography.depthOfFocus V.k2 V.w V.NA := by
  obtain ⟨hk, hNA, hF, hD⟩ := V.ok
  exact ⟨(Lithography.resolution_mono hk hNA h).trans hF, hD⟩

/-- Validate a raw `lithography-resolution` certificate. -/
def verifyLithographyResolution (cert : LithographyResolutionLit) :
    Except String VerifiedLithographyResolution := do
  unless cert.kind = "lithography-resolution" do
    throw s!"kind: expected \"lithography-resolution\", got \"{cert.kind}\""
  checkVector "data" #[cert.k1, cert.k2, cert.wavelength, cert.aperture, cert.feature,
    cert.minFocus] 6
  let k1 := cert.k1.toRat
  let k2 := cert.k2.toRat
  let w := cert.wavelength.toRat
  let NA := cert.aperture.toRat
  let F := cert.feature.toRat
  let D := cert.minFocus.toRat
  if hok : LithographyResolutionCheck k1 k2 w NA F D then
    pure ⟨k1, k2, w, NA, F, D, hok⟩
  else
    unless decide (0 ≤ k1) do throw "k1: must not be negative"
    unless decide (0 < NA) do throw "aperture: must be positive"
    unless decide (Lithography.resolution k1 w NA ≤ F) do
      throw s!"resolution: {showShort (Lithography.resolution k1 w NA)} nm, larger than the \
        {showShort F} nm feature"
    throw s!"depth of focus: {showShort (Lithography.depthOfFocus k2 w NA)} nm, less than the \
      {showShort D} nm claimed"

/-- Parse a JSON string and `verifyLithographyResolution` it. -/
def verifyLithographyResolutionJson (s : String) : Except String VerifiedLithographyResolution := do
  let j ← Json.parse s
  let cert ← fromJson? (α := LithographyResolutionLit) j
  verifyLithographyResolution cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingLithographyResolution

open Englib.Run Englib.Cert

/-- Checks `lithography-resolution` certificates. -/
def checkLithographyResolution : KindCheck := .simple fun contents => do
  let V ← verifyLithographyResolutionJson contents
  pure ("prints",
    s!"  (resolution {showShort (Lithography.resolution V.k1 V.w V.NA)} nm; ",
    ["the Rayleigh scaling with process factors k₁, k₂ measured for this process and resist",
      "overlay, line edge roughness and dose are other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lithography-resolution", check := checkLithographyResolution }]

end Englib.Cert.Kinds.ManufacturingLithographyResolution
