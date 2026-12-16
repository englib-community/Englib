/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.SurfaceArea

/-!
# Specific surface area certificates (JSON)

A `specific-surface` certificate claims that spherical particles of radius `r` and density `ρ` have
at least a given surface per mass, and so do any smaller ones (`Englib.Nanotechnology.SurfaceArea`):
the specific surface is `3 / (ρ r)`.

```json
{ "kind": "specific-surface", "density": {...}, "radius": {...}, "minSurface": {...} }
```

Units: kg/m³, m, m²/kg (or g/cm³, cm, cm²/g).

## Main definitions

* `Cert.SpecificSurfaceLit`, `Cert.VerifiedSpecificSurface`, `Cert.verifySpecificSurfaceJson`.

## Main statements

* `Cert.VerifiedSpecificSurface.surface_ge`: **the particles have at least the specific surface
  claimed**, and so do any smaller ones.

## Tags

certificate, JSON, specific surface area, nanoparticles
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SpecificSurfaceLit where
  /-- Must be `"specific-surface"`. -/
  kind : String
  /-- Density of the material. -/
  density : RatLit
  /-- Radius of the particles. -/
  radius : RatLit
  /-- Smallest specific surface claimed. -/
  minSurface : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive data and `S ρ r ≤ 3`. -/
def SpecificSurfaceCheck (rho r S : ℚ) : Prop :=
  0 < rho ∧ 0 < r ∧ S * (rho * r) ≤ 3

instance (rho r S : ℚ) : Decidable (SpecificSurfaceCheck rho r S) := by
  unfold SpecificSurfaceCheck; infer_instance

/-- A verified `specific-surface` certificate. -/
structure VerifiedSpecificSurface where
  /-- Density of the material. -/
  rho : ℚ
  /-- Radius of the particles. -/
  r : ℚ
  /-- Smallest specific surface claimed. -/
  S : ℚ
  /-- **Proof** of the check. -/
  ok : SpecificSurfaceCheck rho r S

/-- **The particles have at least the specific surface claimed**, and so do any smaller ones. -/
theorem VerifiedSpecificSurface.surface_ge (V : VerifiedSpecificSurface) {s : ℝ} (hs : 0 < s)
    (h : s ≤ V.r) : (V.S : ℝ) ≤ SurfaceArea.specific V.rho s := by
  obtain ⟨hρ, hr, hS⟩ := V.ok
  have hρ' : (0 : ℝ) < V.rho := by exact_mod_cast hρ
  have hS' : (V.S : ℝ) * (V.rho * V.r) ≤ 3 := by exact_mod_cast hS
  unfold SurfaceArea.specific
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt (V.S : ℝ) 0 with h0 | h0
  · have : 0 ≤ (V.rho : ℝ) * s := by positivity
    nlinarith
  · have : (V.rho : ℝ) * s ≤ V.rho * V.r := mul_le_mul_of_nonneg_left h hρ'.le
    nlinarith

/-- Validate a raw `specific-surface` certificate. -/
def verifySpecificSurface (cert : SpecificSurfaceLit) : Except String VerifiedSpecificSurface := do
  unless cert.kind = "specific-surface" do
    throw s!"kind: expected \"specific-surface\", got \"{cert.kind}\""
  checkVector "data" #[cert.density, cert.radius, cert.minSurface] 3
  let rho := cert.density.toRat
  let r := cert.radius.toRat
  let S := cert.minSurface.toRat
  if hok : SpecificSurfaceCheck rho r S then
    pure ⟨rho, r, S, hok⟩
  else
    unless decide (0 < rho ∧ 0 < r) do throw "density, radius: must be positive"
    throw s!"surface: {showShort (3 / (rho * r))} per mass, less than the {showShort S} claimed. \
      A radius of {showShort (3 / (rho * S))} reaches it"

/-- Parse a JSON string and `verifySpecificSurface` it. -/
def verifySpecificSurfaceJson (s : String) : Except String VerifiedSpecificSurface := do
  let j ← Json.parse s
  let cert ← fromJson? (α := SpecificSurfaceLit) j
  verifySpecificSurface cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologySpecificSurface

open Englib.Run Englib.Cert

/-- Checks `specific-surface` certificates. -/
def checkSpecificSurface : KindCheck := .simple fun contents => do
  let V ← verifySpecificSurfaceJson contents
  pure ("surface-ok",
    s!"  ({showShort (3 / (V.rho * V.r))} per mass; ",
    ["smooth, dense spheres of one size: pores add surface, clumping hides it",
      "a gas adsorption (BET) measurement is the usual check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "specific-surface", check := checkSpecificSurface }]

end Englib.Cert.Kinds.NanotechnologySpecificSurface
