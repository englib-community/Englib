/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.Langmuir.Defs

/-!
# Biosorption uptake certificates (JSON)

A `langmuir-uptake` certificate claims that a biosorbent holds at least an uptake at a
concentration, and so at any higher one, never more than its capacity
(`Englib.EnvironmentalBiotech.Langmuir`): `qₘ b C / (1 + b C)`.

```json
{ "kind": "langmuir-uptake", "capacity": {...}, "affinity": {...}, "concentration": {...},
  "minUptake": {...} }
```

Units: mg/g, L/mg, mg/L.

## Main definitions

* `Cert.LangmuirUptakeLit`, `Cert.VerifiedLangmuirUptake`, `Cert.verifyLangmuirUptakeJson`.

## Main statements

* `Cert.VerifiedLangmuirUptake.holds` (in `Englib.Cert.EnvironmentalBiotech.Langmuir.Meaning`):
  **the sorbent holds at least the uptake claimed**.

## Tags

certificate, JSON, biosorption, Langmuir isotherm, adsorption
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LangmuirUptakeLit where
  /-- Must be `"langmuir-uptake"`. -/
  kind : String
  /-- Capacity (mg/g). -/
  capacity : RatLit
  /-- Affinity (L/mg). -/
  affinity : RatLit
  /-- Concentration (mg/L). -/
  concentration : RatLit
  /-- Smallest uptake claimed (mg/g). -/
  minUptake : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive data and the uptake at least the claim. -/
def LangmuirUptakeCheck (qm b C q : Rat) : Prop :=
  0 ≤ qm ∧ 0 ≤ b ∧ 0 ≤ C ∧ q ≤ Langmuir.uptakeQ qm b C

instance (qm b C q : Rat) : Decidable (LangmuirUptakeCheck qm b C q) := by
  unfold LangmuirUptakeCheck; infer_instance

/-- A verified `langmuir-uptake` certificate. -/
structure VerifiedLangmuirUptake where
  /-- Capacity (mg/g). -/
  qm : Rat
  /-- Affinity (L/mg). -/
  b : Rat
  /-- Concentration (mg/L). -/
  C : Rat
  /-- Smallest uptake claimed (mg/g). -/
  q : Rat
  /-- **Proof** of the check. -/
  ok : LangmuirUptakeCheck qm b C q

/-- Validate a raw `langmuir-uptake` certificate. -/
def verifyLangmuirUptake (cert : LangmuirUptakeLit) : Except String VerifiedLangmuirUptake := do
  unless cert.kind = "langmuir-uptake" do
    throw s!"kind: expected \"langmuir-uptake\", got \"{cert.kind}\""
  checkVector "data" #[cert.capacity, cert.affinity, cert.concentration, cert.minUptake] 4
  let qm := cert.capacity.toRat
  let b := cert.affinity.toRat
  let C := cert.concentration.toRat
  let q := cert.minUptake.toRat
  if hok : LangmuirUptakeCheck qm b C q then
    pure ⟨qm, b, C, q, hok⟩
  else
    unless decide (0 ≤ qm ∧ 0 ≤ b ∧ 0 ≤ C) do
      throw "capacity, affinity, concentration: must not be negative"
    throw s!"uptake: {showShort (Langmuir.uptakeQ qm b C)} mg/g, less than the {showShort q} \
      claimed. \
      The capacity is {showShort qm}"

/-- `verifyLangmuirUptake` of a certificate's JSON value. -/
def verifyLangmuirUptakeOfJson (j : Json) : Except String VerifiedLangmuirUptake := do
  let cert ← fromJson? (α := LangmuirUptakeLit) j
  verifyLangmuirUptake cert

/-- Parse a JSON string and `verifyLangmuirUptake` it. -/
def verifyLangmuirUptakeJson (s : String) : Except String VerifiedLangmuirUptake := do
  let j ← Json.parse s
  verifyLangmuirUptakeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechLangmuir

open Englib.Run Englib.Cert

/-- Checks `langmuir-uptake` certificates. -/
def checkLangmuirUptake : KindCheck := .json fun j => do
  let V ← verifyLangmuirUptakeOfJson j
  pure ("holds",
    s!"  ({showShort (Langmuir.uptakeQ V.qm V.b V.C)} mg/g; ",
    ["equilibrium on one kind of site: kinetics and competing ions are other checks",
      "the constants fitted to tests on this sorbent and solution"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "langmuir-uptake", check := checkLangmuirUptake }]

end Englib.Cert.Kinds.EnvironmentalBiotechLangmuir
