/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.LightTie

/-!
# Lightweight tie certificates (JSON)

A `light-tie` certificate claims that a tie of a material carrying a force over a length weighs at
most a mass (`Englib.Aerospace.LightTie`): the mass is `ρ L F / σ`, and any material with a higher
specific strength `σ / ρ` gives a lighter tie.

```json
{ "kind": "light-tie", "density": {...}, "strength": {...}, "length": {...}, "force": {...},
  "maxMass": {...} }
```

Units: kg/m³, Pa, m, N, kg.

## Main definitions

* `Cert.LightTieLit`, `Cert.VerifiedLightTie`, `Cert.verifyLightTieJson`.

## Main statements

* `Cert.VerifiedLightTie.light`: **the tie weighs at most the mass claimed**.

## Tags

certificate, JSON, material selection, specific strength, tie
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LightTieLit where
  /-- Must be `"light-tie"`. -/
  kind : String
  /-- Density (kg/m³). -/
  density : RatLit
  /-- Allowable stress (Pa). -/
  strength : RatLit
  /-- Length (m). -/
  length : RatLit
  /-- Force carried (N). -/
  force : RatLit
  /-- Largest mass claimed (kg). -/
  maxMass : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive density and strength, `L F ≥ 0` and the mass at most the claim. -/
def LightTieCheck (rho sigma L F M : ℚ) : Prop :=
  0 < rho ∧ 0 < sigma ∧ 0 ≤ L * F ∧ LightTie.mass rho sigma L F ≤ M

instance (rho sigma L F M : ℚ) : Decidable (LightTieCheck rho sigma L F M) := by
  unfold LightTieCheck; infer_instance

/-- A verified `light-tie` certificate. -/
structure VerifiedLightTie where
  /-- Density (kg/m³). -/
  rho : ℚ
  /-- Allowable stress (Pa). -/
  sigma : ℚ
  /-- Length (m). -/
  L : ℚ
  /-- Force carried (N). -/
  F : ℚ
  /-- Largest mass claimed (kg). -/
  M : ℚ
  /-- **Proof** of the check. -/
  ok : LightTieCheck rho sigma L F M

/-- **The tie weighs at most the mass claimed**, and so does one of any material with a higher
specific strength. -/
theorem VerifiedLightTie.light (V : VerifiedLightTie) {ρ σ : ℚ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (h : V.sigma / V.rho ≤ σ / ρ) : LightTie.mass ρ σ V.L V.F ≤ V.M := by
  obtain ⟨h1, h2, hLF, hM⟩ := V.ok
  exact (LightTie.mass_le hLF hρ hσ h1 h2 h).trans hM

/-- Validate a raw `light-tie` certificate. -/
def verifyLightTie (cert : LightTieLit) : Except String VerifiedLightTie := do
  unless cert.kind = "light-tie" do
    throw s!"kind: expected \"light-tie\", got \"{cert.kind}\""
  checkVector "data" #[cert.density, cert.strength, cert.length, cert.force, cert.maxMass] 5
  let rho := cert.density.toRat
  let sigma := cert.strength.toRat
  let L := cert.length.toRat
  let F := cert.force.toRat
  let M := cert.maxMass.toRat
  if hok : LightTieCheck rho sigma L F M then
    pure ⟨rho, sigma, L, F, M, hok⟩
  else
    unless decide (0 < rho ∧ 0 < sigma) do throw "density, strength: must be positive"
    unless decide (0 ≤ L * F) do throw "length, force: their product must not be negative"
    let got := LightTie.mass rho sigma L F
    throw s!"mass: {showShort got} kg, above the {showShort M} kg claimed{beyondText got M}"

/-- Parse a JSON string and `verifyLightTie` it. -/
def verifyLightTieJson (s : String) : Except String VerifiedLightTie := do
  let j ← Json.parse s
  let cert ← fromJson? (α := LightTieLit) j
  verifyLightTie cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceLightTie

open Englib.Run Englib.Cert

/-- Checks `light-tie` certificates. -/
def checkLightTie : KindCheck := .simple fun contents => do
  let V ← verifyLightTieJson contents
  pure ("light",
    s!"  ({showShort (LightTie.mass V.rho V.sigma V.L V.F)} kg; ",
    ["tension only: members in bending or buckling need other indices",
      "the allowable stress with the factors of the design code used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "light-tie", check := checkLightTie }]

end Englib.Cert.Kinds.AerospaceLightTie
