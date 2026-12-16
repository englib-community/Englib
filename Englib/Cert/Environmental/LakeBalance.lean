/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.LakeBalance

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

* `Cert.VerifiedLakeBalance.within`: **the lake settles at most at the concentration claimed**.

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
def LakeBalanceCheck (W Q k Vl C : ℚ) : Prop :=
  0 ≤ W ∧ 0 ≤ Vl ∧ 0 < Q + k * Vl ∧ LakeBalance.concentration W Q k Vl ≤ C

instance (W Q k Vl C : ℚ) : Decidable (LakeBalanceCheck W Q k Vl C) := by
  unfold LakeBalanceCheck; infer_instance

/-- A verified `lake-balance` certificate. -/
structure VerifiedLakeBalance where
  /-- Pollutant load (g/day). -/
  W : ℚ
  /-- Outflow (m³/day). -/
  Q : ℚ
  /-- Decay rate (1/day). -/
  k : ℚ
  /-- Lake volume (m³). -/
  Vl : ℚ
  /-- Largest concentration claimed (g/m³). -/
  C : ℚ
  /-- **Proof** of the check. -/
  ok : LakeBalanceCheck W Q k Vl C

/-- **The lake settles at most at the concentration claimed**, and so with faster decay. -/
theorem VerifiedLakeBalance.within (V : VerifiedLakeBalance) {k' : ℚ} (h : V.k ≤ k') :
    LakeBalance.concentration V.W V.Q k' V.Vl ≤ V.C := by
  obtain ⟨hW, hV, hp, hC⟩ := V.ok
  exact (LakeBalance.concentration_anti hW hV hp h).trans hC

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
    let got := LakeBalance.concentration W Q k Vl
    throw s!"concentration: {showShort got} g/m³, above the {showShort C} claimed{beyondText got C}"

/-- Parse a JSON string and `verifyLakeBalance` it. -/
def verifyLakeBalanceJson (s : String) : Except String VerifiedLakeBalance := do
  let j ← Json.parse s
  let cert ← fromJson? (α := LakeBalanceLit) j
  verifyLakeBalance cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalLakeBalance

open Englib.Run Englib.Cert

/-- Checks `lake-balance` certificates. -/
def checkLakeBalance : KindCheck := .simple fun contents => do
  let V ← verifyLakeBalanceJson contents
  pure ("within",
    s!"  ({showShort (LakeBalance.concentration V.W V.Q V.k V.Vl)} g/m³; ",
    ["steady state of one mixed tank: stratification and sediments need more boxes",
      "the limit compared with comes from the water quality standard that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lake-balance", check := checkLakeBalance }]

end Englib.Cert.Kinds.EnvironmentalLakeBalance
