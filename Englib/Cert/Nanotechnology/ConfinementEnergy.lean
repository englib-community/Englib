/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Constants.Defs

/-!
# Confinement energy certificates (JSON)

A `confinement-energy` certificate claims that a level of a particle in a box is at most an energy,
and so in any wider box (`Englib.Nanotechnology.SizeEffects`): `n² h² / (8 m L²)`, with the exact SI
value `Constants.planck`.

```json
{ "kind": "confinement-energy", "mass": {...}, "width": {...}, "level": 1, "maxEnergy": {...} }
```

Units: kg, m, J.

## Main definitions

* `Cert.ConfinementEnergyLit`, `Cert.VerifiedConfinementEnergy`, `Cert.verifyConfinementEnergyJson`.

## Main statements

* `Cert.VerifiedConfinementEnergy.within` (in
  `Englib.Cert.Nanotechnology.ConfinementEnergy.Meaning`): **the level is at most the energy
  claimed**.

## Tags

certificate, JSON, quantum confinement, particle in a box, quantum dot
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ConfinementEnergyLit where
  /-- Must be `"confinement-energy"`. -/
  kind : String
  /-- Particle mass (kg). -/
  mass : RatLit
  /-- Box width (m). -/
  width : RatLit
  /-- Level, from 1. -/
  level : Nat
  /-- Largest energy claimed (J). -/
  maxEnergy : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive mass and width, level from 1, energy at most the claim. -/
def ConfinementEnergyCheck (m L : Rat) (n : Nat) (E : Rat) : Prop :=
  0 < m ∧ 0 < L ∧ 1 ≤ n ∧ (n : Rat) ^ 2 * Constants.planck ^ 2 / (8 * m * L ^ 2) ≤ E

instance (m L : Rat) (n : Nat) (E : Rat) : Decidable (ConfinementEnergyCheck m L n E) := by
  unfold ConfinementEnergyCheck; infer_instance

/-- A verified `confinement-energy` certificate. -/
structure VerifiedConfinementEnergy where
  /-- Particle mass (kg). -/
  m : Rat
  /-- Box width (m). -/
  L : Rat
  /-- Level, from 1. -/
  n : Nat
  /-- Largest energy claimed (J). -/
  E : Rat
  /-- **Proof** of the check. -/
  ok : ConfinementEnergyCheck m L n E

/-- Validate a raw `confinement-energy` certificate. -/
def verifyConfinementEnergy (cert : ConfinementEnergyLit) :
    Except String VerifiedConfinementEnergy := do
  unless cert.kind = "confinement-energy" do
    throw s!"kind: expected \"confinement-energy\", got \"{cert.kind}\""
  checkVector "data" #[cert.mass, cert.width, cert.maxEnergy] 3
  let m := cert.mass.toRat
  let L := cert.width.toRat
  let n := cert.level
  let E := cert.maxEnergy.toRat
  if hok : ConfinementEnergyCheck m L n E then
    pure ⟨m, L, n, E, hok⟩
  else
    unless decide (0 < m ∧ 0 < L) do throw "mass, width: must be positive"
    unless decide (1 ≤ n) do throw "level: from 1"
    throw s!"energy: {showShort ((n : Rat) ^ 2 * Constants.planck ^ 2 / (8 * m * L ^ 2))} J, above \
      the \
      {showShort E} J claimed. A wider box lowers it"

/-- `verifyConfinementEnergy` of a certificate's JSON value. -/
def verifyConfinementEnergyOfJson (j : Json) : Except String VerifiedConfinementEnergy := do
  let cert ← fromJson? (α := ConfinementEnergyLit) j
  verifyConfinementEnergy cert

/-- Parse a JSON string and `verifyConfinementEnergy` it. -/
def verifyConfinementEnergyJson (s : String) : Except String VerifiedConfinementEnergy := do
  let j ← Json.parse s
  verifyConfinementEnergyOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyConfinementEnergy

open Englib.Run Englib.Cert

/-- Checks `confinement-energy` certificates. -/
def checkConfinementEnergy : KindCheck := .json fun j => do
  let V ← verifyConfinementEnergyOfJson j
  pure ("within",
    s!"  ({showShort ((V.n : Rat) ^ 2 * Constants.planck ^ 2 / (8 * V.m * V.L ^ 2))} J; ",
    ["an infinitely deep one-dimensional box: real wells are finite",
      "the particle mass is the effective mass in the material, an input"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "confinement-energy", check := checkConfinementEnergy }]

end Englib.Cert.Kinds.NanotechnologyConfinementEnergy
