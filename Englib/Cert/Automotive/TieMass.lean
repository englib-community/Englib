/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.Lightweight.Defs

/-!
# Stiff tie mass certificates (JSON)

A `stiff-tie-mass` certificate claims that a tie (a rod in tension) of length `L` with the stiffness
`k` weighs at most a given mass in a material of density `ρ` and modulus `E`, and so in every
material with a lower `ρ / E` (`Englib.Automotive.Lightweight`): the mass is `ρ k L² / E`.

```json
{ "kind": "stiff-tie-mass", "density": {...}, "modulus": {...}, "stiffness": {...}, "length":
  {...}, "maxMass": {...} }
```

Units: SI (kg/m³, Pa, N/m, m, kg).

## Main definitions

* `Cert.TieMassLit`, `Cert.VerifiedTieMass`, `Cert.verifyTieMassJson`.

## Main statements

* `Cert.VerifiedTieMass.mass_le` (in `Englib.Cert.Automotive.TieMass.Meaning`): **the tie weighs at
  most the claim**, in this material and in
  any with a lower `ρ / E`.

## Tags

certificate, JSON, lightweight design, material choice, stiffness
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TieMassLit where
  /-- Must be `"stiff-tie-mass"`. -/
  kind : String
  /-- Density of the material (kg/m³). -/
  density : RatLit
  /-- Young's modulus (Pa). -/
  modulus : RatLit
  /-- Stiffness asked (N/m). -/
  stiffness : RatLit
  /-- Length (m). -/
  length : RatLit
  /-- Largest mass claimed (kg). -/
  maxMass : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the mass at most the claim. -/
def TieMassCheck (rho E k L m : Rat) : Prop :=
  0 < E ∧ 0 < k ∧ 0 < L ∧ Lightweight.tieMassQ rho E k L ≤ m

instance (rho E k L m : Rat) : Decidable (TieMassCheck rho E k L m) := by
  unfold TieMassCheck; infer_instance

/-- A verified `stiff-tie-mass` certificate. -/
structure VerifiedTieMass where
  /-- Density of the material (kg/m³). -/
  rho : Rat
  /-- Young's modulus (Pa). -/
  E : Rat
  /-- Stiffness asked (N/m). -/
  k : Rat
  /-- Length (m). -/
  L : Rat
  /-- Largest mass claimed (kg). -/
  m : Rat
  /-- **Proof** of the check. -/
  ok : TieMassCheck rho E k L m
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("density", rho)]

/-- Validate a raw `stiff-tie-mass` certificate. -/
def verifyTieMass (c : TieMassLit) : Except String VerifiedTieMass := do
  unless c.kind = "stiff-tie-mass" do
    throw s!"kind: expected \"stiff-tie-mass\", got \"{c.kind}\""
  checkVector "data" #[c.density, c.modulus, c.stiffness, c.length, c.maxMass] 5
  let rho := c.density.toRat
  let E := c.modulus.toRat
  let k := c.stiffness.toRat
  let L := c.length.toRat
  let m := c.maxMass.toRat
  let hs ← possible? [("density", rho)]
  if h : TieMassCheck rho E k L m then
    pure ⟨rho, E, k, L, m, h, hs.down⟩
  else
    unless decide (0 < E ∧ 0 < k ∧ 0 < L) do throw "modulus, stiffness, length: must be positive"
    let got := Lightweight.tieMassQ rho E k L
    throw s!"mass: {showShort got} kg, above the {showShort m} kg claimed{beyondText got m}. A \
      material with ρ/E at most {showShort (m / (k * L ^ 2))} meets it"

/-- `verifyTieMass` of a certificate's JSON value. -/
def verifyTieMassOfJson (j : Json) : Except String VerifiedTieMass := do
  let c ← fromJson? (α := TieMassLit) j
  verifyTieMass c

/-- Parse a JSON string and `verifyTieMass` it. -/
def verifyTieMassJson (s : String) : Except String VerifiedTieMass := do
  let j ← Json.parse s
  verifyTieMassOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveTieMass

open Englib.Run Englib.Cert

/-- Checks `stiff-tie-mass` certificates. -/
def checkTieMass : KindCheck := .json fun j => do
  let V ← verifyTieMassOfJson j
  pure ("mass-ok",
    s!"  ({showShort (Lightweight.tieMassQ V.rho V.E V.k V.L)} kg; ",
    ["a straight tie in tension, linear elastic",
      "strength and joints are other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "stiff-tie-mass", check := checkTieMass }]

end Englib.Cert.Kinds.AutomotiveTieMass
