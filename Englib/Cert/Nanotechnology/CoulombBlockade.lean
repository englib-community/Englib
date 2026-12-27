/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Constants.Defs
public import Englib.Nanotechnology.CoulombBlockade.Defs

/-!
# Coulomb blockade certificates (JSON)

A `coulomb-blockade` certificate claims that the charging energy `e² / (2 C)` of an island is at
least a multiple of the thermal energy `k_B T`, and so for any smaller island
(`Englib.Nanotechnology.CoulombBlockade`), with the exact SI values `Constants.elementaryCharge` and
`Constants.boltzmann`.

```json
{ "kind": "coulomb-blockade", "capacitance": {...}, "temperature": {...}, "ratio": {...} }
```

Units: F, K.

## Main definitions

* `Cert.CoulombBlockadeLit`, `Cert.VerifiedCoulombBlockade`, `Cert.verifyCoulombBlockadeJson`.

## Main statements

* `Cert.VerifiedCoulombBlockade.blocks` (in `Englib.Cert.Nanotechnology.CoulombBlockade.Meaning`):
  **the charging energy is at least the multiple claimed**.

## Tags

certificate, JSON, Coulomb blockade, single-electron transistor, charging energy
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CoulombBlockadeLit where
  /-- Must be `"coulomb-blockade"`. -/
  kind : String
  /-- Island capacitance (F). -/
  capacitance : RatLit
  /-- Temperature (K). -/
  temperature : RatLit
  /-- Multiple of the thermal energy claimed. -/
  ratio : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive capacitance and the charging energy at least `r k_B T`. -/
def CoulombBlockadeCheck (C T r : Rat) : Prop :=
  0 < C ∧ r * (Constants.boltzmann * T) ≤ CoulombBlockade.chargingQ Constants.elementaryCharge C

instance (C T r : Rat) : Decidable (CoulombBlockadeCheck C T r) := by
  unfold CoulombBlockadeCheck; infer_instance

/-- A verified `coulomb-blockade` certificate. -/
structure VerifiedCoulombBlockade where
  /-- Island capacitance (F). -/
  C : Rat
  /-- Temperature (K). -/
  T : Rat
  /-- Multiple of the thermal energy claimed. -/
  r : Rat
  /-- **Proof** of the check. -/
  ok : CoulombBlockadeCheck C T r
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("temperature", T), ("ratio", r)]

/-- Validate a raw `coulomb-blockade` certificate. -/
def verifyCoulombBlockade (cert : CoulombBlockadeLit) : Except String VerifiedCoulombBlockade := do
  unless cert.kind = "coulomb-blockade" do
    throw s!"kind: expected \"coulomb-blockade\", got \"{cert.kind}\""
  checkVector "data" #[cert.capacitance, cert.temperature, cert.ratio] 3
  let C := cert.capacitance.toRat
  let T := cert.temperature.toRat
  let r := cert.ratio.toRat
  let hs ← possible? [("temperature", T), ("ratio", r)]
  if hok : CoulombBlockadeCheck C T r then
    pure ⟨C, T, r, hok, hs.down⟩
  else
    unless decide (0 < C) do throw "capacitance: must be positive"
    throw s!"charging: {showShort (CoulombBlockade.chargingQ Constants.elementaryCharge C)} J, \
      less \
      than {showShort (r * (Constants.boltzmann * T))} J. A smaller island or a lower \
      temperature helps"

/-- `verifyCoulombBlockade` of a certificate's JSON value. -/
def verifyCoulombBlockadeOfJson (j : Json) : Except String VerifiedCoulombBlockade := do
  let cert ← fromJson? (α := CoulombBlockadeLit) j
  verifyCoulombBlockade cert

/-- Parse a JSON string and `verifyCoulombBlockade` it. -/
def verifyCoulombBlockadeJson (s : String) : Except String VerifiedCoulombBlockade := do
  let j ← Json.parse s
  verifyCoulombBlockadeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyCoulombBlockade

open Englib.Run Englib.Cert

/-- Checks `coulomb-blockade` certificates. -/
def checkCoulombBlockade : KindCheck := .json fun j => do
  let V ← verifyCoulombBlockadeOfJson j
  pure ("blocks",
    s!"  ({showShort (CoulombBlockade.chargingQ Constants.elementaryCharge V.C)} J; ",
    ["the classical charging energy, with tunnel resistances well above the resistance quantum",
      "the multiple needed is the designer's choice"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "coulomb-blockade", check := checkCoulombBlockade }]

end Englib.Cert.Kinds.NanotechnologyCoulombBlockade
