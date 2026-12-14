/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Resources.Electrowinning

/-!
# Electrowinning certificates (JSON)

An `electrowinning-mass` certificate claims that a current plates at least a mass of metal in a time
(`Englib.Resources.Electrowinning`, Faraday): `e I t M / (z F)`, with the current efficiency `e`.
The Faraday constant is an input carried in the certificate.

```json
{ "kind": "electrowinning-mass", "efficiency": {...}, "current": {...}, "time": {...},
  "molarMass": {...}, "charge": {...}, "faraday": {...}, "minMass": {...} }
```

Units: A, s, g/mol, C/mol, g.

## Main definitions

* `Cert.ElectrowinningMassLit`, `Cert.VerifiedElectrowinningMass`,
  `Cert.verifyElectrowinningMassJson`.

## Main statements

* `Cert.VerifiedElectrowinningMass.plates`: **the cell plates at least the mass claimed**.

## Tags

certificate, JSON, electrowinning, Faraday's law, metal recovery
-/

@[expose] public section

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ElectrowinningMassLit where
  /-- Must be `"electrowinning-mass"`. -/
  kind : String
  /-- Current efficiency. -/
  efficiency : RatLit
  /-- Current (A). -/
  current : RatLit
  /-- Time (s). -/
  time : RatLit
  /-- Molar mass (g/mol). -/
  molarMass : RatLit
  /-- Electrons per ion. -/
  charge : RatLit
  /-- Faraday constant (C/mol). -/
  faraday : RatLit
  /-- Smallest mass claimed (g). -/
  minMass : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive charge and constant, and the mass at least the claim. -/
def ElectrowinningMassCheck (e I t M z F m : ℚ) : Prop :=
  0 < z ∧ 0 < F ∧ m ≤ Electrowinning.mass e I t M z F

instance (e I t M z F m : ℚ) : Decidable (ElectrowinningMassCheck e I t M z F m) := by
  unfold ElectrowinningMassCheck; infer_instance

/-- A verified `electrowinning-mass` certificate. -/
structure VerifiedElectrowinningMass where
  /-- Current efficiency. -/
  e : ℚ
  /-- Current (A). -/
  I : ℚ
  /-- Time (s). -/
  t : ℚ
  /-- Molar mass (g/mol). -/
  M : ℚ
  /-- Electrons per ion. -/
  z : ℚ
  /-- Faraday constant (C/mol). -/
  F : ℚ
  /-- Smallest mass claimed (g). -/
  m : ℚ
  /-- **Proof** of the check. -/
  ok : ElectrowinningMassCheck e I t M z F m

/-- **The cell plates at least the mass claimed.** -/
theorem VerifiedElectrowinningMass.plates (V : VerifiedElectrowinningMass) :
    V.m ≤ Electrowinning.mass V.e V.I V.t V.M V.z V.F :=
  V.ok.2.2

/-- Validate a raw `electrowinning-mass` certificate. -/
def verifyElectrowinningMass (cert : ElectrowinningMassLit) :
    Except String VerifiedElectrowinningMass := do
  unless cert.kind = "electrowinning-mass" do
    throw s!"kind: expected \"electrowinning-mass\", got \"{cert.kind}\""
  checkVector "data" #[cert.efficiency, cert.current, cert.time, cert.molarMass, cert.charge,
    cert.faraday, cert.minMass] 7
  let e := cert.efficiency.toRat
  let I := cert.current.toRat
  let t := cert.time.toRat
  let M := cert.molarMass.toRat
  let z := cert.charge.toRat
  let F := cert.faraday.toRat
  let m := cert.minMass.toRat
  if hok : ElectrowinningMassCheck e I t M z F m then
    pure ⟨e, I, t, M, z, F, m, hok⟩
  else
    unless decide (0 < z ∧ 0 < F) do throw "charge, faraday: must be positive"
    let got := Electrowinning.mass e I t M z F
    throw s!"mass: {showShort got} g, less than the {showShort m} g claimed{beyondText got m}"

/-- Parse a JSON string and `verifyElectrowinningMass` it. -/
def verifyElectrowinningMassJson (s : String) : Except String VerifiedElectrowinningMass := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ElectrowinningMassLit) j
  verifyElectrowinningMass cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ResourcesElectrowinning

open Lean Englib.Cert

/-- Checks `electrowinning-mass` certificates. -/
def checkElectrowinningMass : KindCheck := .simple fun contents => do
  let V ← verifyElectrowinningMassJson contents
  pure ("plates",
    s!"  ({showShort (Electrowinning.mass V.e V.I V.t V.M V.z V.F)} g; ",
    ["the current efficiency measured for this cell: side reactions take the rest",
      "the Faraday constant as given in the certificate"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "electrowinning-mass", check := checkElectrowinningMass }]

end Englib.Cert.Kinds.ResourcesElectrowinning
