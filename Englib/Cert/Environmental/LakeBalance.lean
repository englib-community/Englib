/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.LakeBalance.Defs

/-!
# Lake pollutant balance certificates (JSON)

A `lake-balance` certificate claims that a well-mixed lake settles at most at a concentration of a
pollutant, and so with any faster decay (`Englib.Environmental.LakeBalance`): `W / (Q + k V)`.

```json
{ "kind": "lake-balance", "load": {...}, "outflow": {...}, "decay": {...}, "volume": {...},
  "maxConcentration": {...} }
```

Units: g/day, m³/day, 1/day, m³, g/m³.

## Main definitions

* `Cert.LakeBalanceLit`, `Cert.VerifiedLakeBalance`, `Cert.verifyLakeBalanceJson`.

## Main statements

* `Cert.VerifiedLakeBalance.within` (in `Englib.Cert.Environmental.LakeBalance.Meaning`): **the lake
  settles at most at the concentration claimed**.

## Tags

certificate, JSON, lake, mass balance, water quality
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LakeBalanceLit where
  /-- Must be `"lake-balance"`. -/
  kind : String
  /-- Pollutant load (g/day). -/
  load : RatLit
  /-- Outflow (m³/day). -/
  outflow : RatLit
  /-- Decay rate (1/day). -/
  decay : RatLit
  /-- Lake volume (m³). -/
  volume : RatLit
  /-- Largest concentration claimed (g/m³). -/
  maxConcentration : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the concentration at most the claim. -/
def LakeBalanceCheck (W Q k Vl C : Rat) : Prop :=
  0 ≤ W ∧ 0 ≤ Vl ∧ 0 < Q + k * Vl ∧ LakeBalance.concentrationQ W Q k Vl ≤ C

instance (W Q k Vl C : Rat) : Decidable (LakeBalanceCheck W Q k Vl C) := by
  unfold LakeBalanceCheck; infer_instance

/-- A verified `lake-balance` certificate. -/
structure VerifiedLakeBalance where
  /-- Pollutant load (g/day). -/
  W : Rat
  /-- Outflow (m³/day). -/
  Q : Rat
  /-- Decay rate (1/day). -/
  k : Rat
  /-- Lake volume (m³). -/
  Vl : Rat
  /-- Largest concentration claimed (g/m³). -/
  C : Rat
  /-- **Proof** of the check. -/
  ok : LakeBalanceCheck W Q k Vl C

/-- Validate a raw `lake-balance` certificate. -/
def verifyLakeBalance (cert : LakeBalanceLit) : Except String VerifiedLakeBalance := do
  unless cert.kind = "lake-balance" do
    throw s!"kind: expected \"lake-balance\", got \"{cert.kind}\""
  checkVector "data" #[cert.load, cert.outflow, cert.decay, cert.volume, cert.maxConcentration] 5
  let W := cert.load.toRat
  let Q := cert.outflow.toRat
  let k := cert.decay.toRat
  let Vl := cert.volume.toRat
  let C := cert.maxConcentration.toRat
  if hok : LakeBalanceCheck W Q k Vl C then
    pure ⟨W, Q, k, Vl, C, hok⟩
  else
    unless decide (0 ≤ W ∧ 0 ≤ Vl) do throw "load, volume: must not be negative"
    unless decide (0 < Q + k * Vl) do throw "outflow, decay: Q + k V must be positive"
    let got := LakeBalance.concentrationQ W Q k Vl
    throw s!"concentration: {showShort got} g/m³, above the {showShort C} claimed{beyondText got C}"

/-- `verifyLakeBalance` of a certificate's JSON value. -/
def verifyLakeBalanceOfJson (j : Json) : Except String VerifiedLakeBalance := do
  let cert ← fromJson? (α := LakeBalanceLit) j
  verifyLakeBalance cert

/-- Parse a JSON string and `verifyLakeBalance` it. -/
def verifyLakeBalanceJson (s : String) : Except String VerifiedLakeBalance := do
  let j ← Json.parse s
  verifyLakeBalanceOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalLakeBalance

open Englib.Run Englib.Cert

/-- Checks `lake-balance` certificates. -/
def checkLakeBalance : KindCheck := .json fun j => do
  let V ← verifyLakeBalanceOfJson j
  pure ("within",
    s!"  ({showShort (LakeBalance.concentrationQ V.W V.Q V.k V.Vl)} g/m³; ",
    ["steady state of one mixed tank: stratification and sediments need more boxes",
      "the limit compared with comes from the water quality standard that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lake-balance", check := checkLakeBalance }]

end Englib.Cert.Kinds.EnvironmentalLakeBalance
