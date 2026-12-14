/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.CoulombBlockade

/-!
# Coulomb blockade certificates (JSON)

A `coulomb-blockade` certificate claims that the charging energy `e² / (2 C)` of an island is at
least a multiple of the thermal energy `k_B T`, and so for any smaller island
(`Englib.Nanotechnology.CoulombBlockade`). The elementary charge and Boltzmann's constant are inputs
carried in the certificate.

```json
{ "kind": "coulomb-blockade", "charge": {...}, "capacitance": {...}, "boltzmann": {...},
  "temperature": {...}, "ratio": {...} }
```

Units: C, F, J/K, K.

## Main definitions

* `Cert.CoulombBlockadeLit`, `Cert.VerifiedCoulombBlockade`, `Cert.verifyCoulombBlockadeJson`.

## Main statements

* `Cert.VerifiedCoulombBlockade.blocks`: **the charging energy is at least the multiple claimed**.

## Tags

certificate, JSON, Coulomb blockade, single-electron transistor, charging energy
-/

@[expose] public section

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CoulombBlockadeLit where
  /-- Must be `"coulomb-blockade"`. -/
  kind : String
  /-- Elementary charge (C). -/
  charge : RatLit
  /-- Island capacitance (F). -/
  capacitance : RatLit
  /-- Boltzmann's constant (J/K). -/
  boltzmann : RatLit
  /-- Temperature (K). -/
  temperature : RatLit
  /-- Multiple of the thermal energy claimed. -/
  ratio : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive capacitance and the charging energy at least `r k_B T`. -/
def CoulombBlockadeCheck (e C kB T r : ℚ) : Prop :=
  0 < C ∧ r * (kB * T) ≤ CoulombBlockade.charging e C

instance (e C kB T r : ℚ) : Decidable (CoulombBlockadeCheck e C kB T r) := by
  unfold CoulombBlockadeCheck; infer_instance

/-- A verified `coulomb-blockade` certificate. -/
structure VerifiedCoulombBlockade where
  /-- Elementary charge (C). -/
  e : ℚ
  /-- Island capacitance (F). -/
  C : ℚ
  /-- Boltzmann's constant (J/K). -/
  kB : ℚ
  /-- Temperature (K). -/
  T : ℚ
  /-- Multiple of the thermal energy claimed. -/
  r : ℚ
  /-- **Proof** of the check. -/
  ok : CoulombBlockadeCheck e C kB T r

/-- **The charging energy is at least the multiple claimed**, for this island and any smaller. -/
theorem VerifiedCoulombBlockade.blocks (V : VerifiedCoulombBlockade) {C' : ℚ} (h0 : 0 < C')
    (h : C' ≤ V.C) : V.r * (V.kB * V.T) ≤ CoulombBlockade.charging V.e C' :=
  V.ok.2.trans (CoulombBlockade.charging_anti h0 h)

/-- Validate a raw `coulomb-blockade` certificate. -/
def verifyCoulombBlockade (cert : CoulombBlockadeLit) : Except String VerifiedCoulombBlockade := do
  unless cert.kind = "coulomb-blockade" do
    throw s!"kind: expected \"coulomb-blockade\", got \"{cert.kind}\""
  checkVector "data" #[cert.charge, cert.capacitance, cert.boltzmann, cert.temperature, cert.ratio]
    5
  let e := cert.charge.toRat
  let C := cert.capacitance.toRat
  let kB := cert.boltzmann.toRat
  let T := cert.temperature.toRat
  let r := cert.ratio.toRat
  if hok : CoulombBlockadeCheck e C kB T r then
    pure ⟨e, C, kB, T, r, hok⟩
  else
    unless decide (0 < C) do throw "capacitance: must be positive"
    throw s!"charging: {showShort (CoulombBlockade.charging e C)} J, less than \
      {showShort (r * (kB * T))} J. A smaller island or a lower temperature helps"

/-- Parse a JSON string and `verifyCoulombBlockade` it. -/
def verifyCoulombBlockadeJson (s : String) : Except String VerifiedCoulombBlockade := do
  let j ← Json.parse s
  let cert ← fromJson? (α := CoulombBlockadeLit) j
  verifyCoulombBlockade cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyCoulombBlockade

open Lean Englib.Cert

/-- Checks `coulomb-blockade` certificates. -/
def checkCoulombBlockade : KindCheck := .simple fun contents => do
  let V ← verifyCoulombBlockadeJson contents
  pure ("blocks",
    s!"  ({showShort (CoulombBlockade.charging V.e V.C)} J; ",
    ["the classical charging energy, with tunnel resistances well above the resistance quantum",
      "the multiple needed is the designer's choice"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "coulomb-blockade", check := checkCoulombBlockade }]

end Englib.Cert.Kinds.NanotechnologyCoulombBlockade
