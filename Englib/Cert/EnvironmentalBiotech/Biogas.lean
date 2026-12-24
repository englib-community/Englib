/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.Biogas.Defs

/-!
# Biogas certificates (JSON)

A `biogas` certificate claims that the feed of a digester gives at least the energy needed.

```json
{ "kind": "biogas", "solids": {}, "methaneYield": {}, "heatingValue": {}, "energy": {} }
```

Units: kg of volatile solids, m³ of methane per kg, MJ per m³, MJ. The methane yield is measured on
the feed.

## Main definitions

* `Cert.BiogasLit`, `Cert.VerifiedBiogas`, `Cert.verifyBiogasJson`.

## Main statements

* `Cert.VerifiedBiogas.enough` (in `Englib.Cert.EnvironmentalBiotech.Biogas.Meaning`): **the feed is
  at least `E / (B H)`**.

## Tags

certificate, JSON, biogas, anaerobic digestion
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BiogasLit where
  /-- Must be `"biogas"`. -/
  kind : String
  /-- Volatile solids fed (kg). -/
  solids : RatLit
  /-- Methane yield (m³/kg). -/
  methaneYield : RatLit
  /-- Heating value (MJ/m³). -/
  heatingValue : RatLit
  /-- Energy needed (MJ). -/
  energy : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `biogas` certificate. -/
structure VerifiedBiogas where
  /-- Volatile solids fed (kg). -/
  VS : Rat
  /-- Methane yield (m³/kg). -/
  B : Rat
  /-- Heating value (MJ/m³). -/
  H : Rat
  /-- Energy needed (MJ). -/
  E : Rat
  /-- **Proof** of the check. -/
  ok : 0 < B * H ∧ E ≤ Biogas.energyQ VS B H

/-- Validate a raw `biogas` certificate. -/
def verifyBiogas (c : BiogasLit) : Except String VerifiedBiogas := do
  unless c.kind = "biogas" do throw s!"kind: expected \"biogas\", got \"{c.kind}\""
  checkVector "data" #[c.solids, c.methaneYield, c.heatingValue, c.energy] 4
  let VS := c.solids.toRat
  let B := c.methaneYield.toRat
  let H := c.heatingValue.toRat
  let E := c.energy.toRat
  if h : 0 < B * H ∧ E ≤ Biogas.energyQ VS B H then
    pure ⟨VS, B, H, E, h⟩
  else
    unless decide (0 < B * H) do throw "methaneYield, heatingValue: must be positive"
    throw s!"the feed gives {showDec (Biogas.energyQ VS B H) 0} MJ; {showDec E 0} MJ are needed"

/-- `verifyBiogas` of a certificate's JSON value. -/
def verifyBiogasOfJson (j : Json) : Except String VerifiedBiogas := do
  let c ← fromJson? (α := BiogasLit) j
  verifyBiogas c

/-- Parse a JSON string and `verifyBiogas` it. -/
def verifyBiogasJson (s : String) : Except String VerifiedBiogas := do
  let j ← Json.parse s
  verifyBiogasOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechBiogas

open Englib.Run Englib.Cert

/-- Checks `biogas` certificates. -/
def checkBiogas : KindCheck := .json fun j => do
  let V ← verifyBiogasOfJson j
  pure ("enough-energy",
    s!"  ({V.VS} kg fed; ",
    ["methane yield measured on the feed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "biogas", check := checkBiogas }]

end Englib.Cert.Kinds.EnvironmentalBiotechBiogas
