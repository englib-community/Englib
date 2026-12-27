/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.LightTie.Defs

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

* `Cert.VerifiedLightTie.light` (in `Englib.Cert.Aerospace.LightTie.Meaning`): **the tie weighs at
  most the mass claimed**.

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
def LightTieCheck (rho sigma L F M : Rat) : Prop :=
  0 < rho ∧ 0 < sigma ∧ 0 ≤ L * F ∧ LightTie.massQ rho sigma L F ≤ M

instance (rho sigma L F M : Rat) : Decidable (LightTieCheck rho sigma L F M) := by
  unfold LightTieCheck; infer_instance

/-- A verified `light-tie` certificate. -/
structure VerifiedLightTie where
  /-- Density (kg/m³). -/
  rho : Rat
  /-- Allowable stress (Pa). -/
  sigma : Rat
  /-- Length (m). -/
  L : Rat
  /-- Force carried (N). -/
  F : Rat
  /-- Largest mass claimed (kg). -/
  M : Rat
  /-- **Proof** of the check. -/
  ok : LightTieCheck rho sigma L F M
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("length", L), ("force", F)]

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
  let hs ← possible? [("length", L), ("force", F)]
  if hok : LightTieCheck rho sigma L F M then
    pure ⟨rho, sigma, L, F, M, hok, hs.down⟩
  else
    unless decide (0 < rho ∧ 0 < sigma) do throw "density, strength: must be positive"
    unless decide (0 ≤ L * F) do throw "length, force: their product must not be negative"
    let got := LightTie.massQ rho sigma L F
    throw s!"mass: {showShort got} kg, above the {showShort M} kg claimed{beyondText got M}"

/-- `verifyLightTie` of a certificate's JSON value. -/
def verifyLightTieOfJson (j : Json) : Except String VerifiedLightTie := do
  let cert ← fromJson? (α := LightTieLit) j
  verifyLightTie cert

/-- Parse a JSON string and `verifyLightTie` it. -/
def verifyLightTieJson (s : String) : Except String VerifiedLightTie := do
  let j ← Json.parse s
  verifyLightTieOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceLightTie

open Englib.Run Englib.Cert

/-- Checks `light-tie` certificates. -/
def checkLightTie : KindCheck := .json fun j => do
  let V ← verifyLightTieOfJson j
  pure ("light",
    s!"  ({showShort (LightTie.massQ V.rho V.sigma V.L V.F)} kg; ",
    ["tension only: members in bending or buckling need other indices",
      "the allowable stress with the factors of the design code used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "light-tie", check := checkLightTie }]

end Englib.Cert.Kinds.AerospaceLightTie
