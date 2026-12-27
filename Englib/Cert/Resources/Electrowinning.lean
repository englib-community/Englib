/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Constants.Defs
public import Englib.Resources.Electrowinning.Defs

/-!
# Electrowinning certificates (JSON)

An `electrowinning-mass` certificate claims that a current plates at least a mass of metal in a time
(`Englib.Resources.Electrowinning`, Faraday): `e I t M / (z F)`, with the current efficiency `e`.
The Faraday constant is the exact value `Constants.faraday` (`N_A e`).

```json
{ "kind": "electrowinning-mass", "efficiency": {...}, "current": {...}, "time": {...},
  "molarMass": {...}, "charge": {...}, "minMass": {...} }
```

Units: A, s, g/mol, g.

## Main definitions

* `Cert.ElectrowinningMassLit`, `Cert.VerifiedElectrowinningMass`,
  `Cert.verifyElectrowinningMassJson`.

## Main statements

* `Cert.VerifiedElectrowinningMass.plates`: **the cell plates at least the mass claimed**.

## Tags

certificate, JSON, electrowinning, Faraday's law, metal recovery
-/

@[expose] public section

open Englib.Run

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
  /-- Smallest mass claimed (g). -/
  minMass : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive charge number and the mass at least the claim. -/
def ElectrowinningMassCheck (e I t M z m : Rat) : Prop :=
  0 < z ∧ m ≤ Electrowinning.massQ e I t M z Constants.faraday

instance (e I t M z m : Rat) : Decidable (ElectrowinningMassCheck e I t M z m) := by
  unfold ElectrowinningMassCheck; infer_instance

/-- A verified `electrowinning-mass` certificate. -/
structure VerifiedElectrowinningMass where
  /-- Current efficiency. -/
  e : Rat
  /-- Current (A). -/
  I : Rat
  /-- Time (s). -/
  t : Rat
  /-- Molar mass (g/mol). -/
  M : Rat
  /-- Electrons per ion. -/
  z : Rat
  /-- Smallest mass claimed (g). -/
  m : Rat
  /-- **Proof** of the check. -/
  ok : ElectrowinningMassCheck e I t M z m
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("current", I), ("time", t), ("molarMass", M)] [("efficiency", e)]

/-- **The cell plates at least the mass claimed.** -/
theorem VerifiedElectrowinningMass.plates (V : VerifiedElectrowinningMass) :
    V.m ≤ Electrowinning.massQ V.e V.I V.t V.M V.z Constants.faraday :=
  V.ok.2

/-- Validate a raw `electrowinning-mass` certificate. -/
def verifyElectrowinningMass (cert : ElectrowinningMassLit) :
    Except String VerifiedElectrowinningMass := do
  unless cert.kind = "electrowinning-mass" do
    throw s!"kind: expected \"electrowinning-mass\", got \"{cert.kind}\""
  checkVector "data" #[cert.efficiency, cert.current, cert.time, cert.molarMass, cert.charge,
    cert.minMass] 6
  let e := cert.efficiency.toRat
  let I := cert.current.toRat
  let t := cert.time.toRat
  let M := cert.molarMass.toRat
  let z := cert.charge.toRat
  let m := cert.minMass.toRat
  let hs ← possible? [("current", I), ("time", t), ("molarMass", M)] [("efficiency", e)]
  if hok : ElectrowinningMassCheck e I t M z m then
    pure ⟨e, I, t, M, z, m, hok, hs.down⟩
  else
    unless decide (0 < z) do throw "charge: must be positive"
    let got := Electrowinning.massQ e I t M z Constants.faraday
    throw s!"mass: {showShort got} g, less than the {showShort m} g claimed{beyondText got m}"

/-- `verifyElectrowinningMass` of a certificate's JSON value. -/
def verifyElectrowinningMassOfJson (j : Json) : Except String VerifiedElectrowinningMass := do
  let cert ← fromJson? (α := ElectrowinningMassLit) j
  verifyElectrowinningMass cert

/-- Parse a JSON string and `verifyElectrowinningMass` it. -/
def verifyElectrowinningMassJson (s : String) : Except String VerifiedElectrowinningMass := do
  let j ← Json.parse s
  verifyElectrowinningMassOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ResourcesElectrowinning

open Englib.Run Englib.Cert

/-- Checks `electrowinning-mass` certificates. -/
def checkElectrowinningMass : KindCheck := .json fun j => do
  let V ← verifyElectrowinningMassOfJson j
  pure ("plates",
    s!"  ({showShort (Electrowinning.massQ V.e V.I V.t V.M V.z Constants.faraday)} g; ",
    ["the current efficiency measured for this cell: side reactions take the rest",
      "the whole current through the cathodes considered"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "electrowinning-mass", check := checkElectrowinningMass }]

end Englib.Cert.Kinds.ResourcesElectrowinning
