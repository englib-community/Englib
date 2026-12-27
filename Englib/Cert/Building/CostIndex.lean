/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.CostIndex.Defs

/-!
# Cost index update certificates (JSON)

A `cost-index` certificate claims that a cost brought from one date to another with a price index
stays within a budget (`Englib.Building.CostIndex`): the updated cost is `C I₁ / I₀`, and updating
through any intermediate date gives the same.

```json
{ "kind": "cost-index", "cost": {...}, "indexFrom": {...}, "indexTo": {...}, "budget": {...} }
```

Units: one currency; the indices have none.

## Main definitions

* `Cert.CostIndexLit`, `Cert.VerifiedCostIndex`, `Cert.verifyCostIndexJson`.

## Main statements

* `Cert.VerifiedCostIndex.within` (in `Englib.Cert.Building.CostIndex.Meaning`): **the updated cost
  is within the budget**.

## Tags

certificate, JSON, cost index, escalation, budget
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CostIndexLit where
  /-- Must be `"cost-index"`. -/
  kind : String
  /-- Cost at the first date. -/
  cost : RatLit
  /-- Index at the first date. -/
  indexFrom : RatLit
  /-- Index at the second date. -/
  indexTo : RatLit
  /-- Budget at the second date. -/
  budget : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive first index and the updated cost within the budget. -/
def CostIndexCheck (C I0 I1 B : Rat) : Prop :=
  0 < I0 ∧ CostIndex.updateQ C I0 I1 ≤ B

instance (C I0 I1 B : Rat) : Decidable (CostIndexCheck C I0 I1 B) := by
  unfold CostIndexCheck; infer_instance

/-- A verified `cost-index` certificate. -/
structure VerifiedCostIndex where
  /-- Cost at the first date. -/
  C : Rat
  /-- Index at the first date. -/
  I0 : Rat
  /-- Index at the second date. -/
  I1 : Rat
  /-- Budget at the second date. -/
  B : Rat
  /-- **Proof** of the check. -/
  ok : CostIndexCheck C I0 I1 B
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("cost", C), ("indexTo", I1)]

/-- Validate a raw `cost-index` certificate. -/
def verifyCostIndex (cert : CostIndexLit) : Except String VerifiedCostIndex := do
  unless cert.kind = "cost-index" do
    throw s!"kind: expected \"cost-index\", got \"{cert.kind}\""
  checkVector "data" #[cert.cost, cert.indexFrom, cert.indexTo, cert.budget] 4
  let C := cert.cost.toRat
  let I0 := cert.indexFrom.toRat
  let I1 := cert.indexTo.toRat
  let B := cert.budget.toRat
  let hs ← possible? [("cost", C), ("indexTo", I1)]
  if hok : CostIndexCheck C I0 I1 B then
    pure ⟨C, I0, I1, B, hok, hs.down⟩
  else
    unless decide (0 < I0) do throw "indexFrom: must be positive"
    let got := CostIndex.updateQ C I0 I1
    throw s!"cost: {showShort got} at the second date, above the budget of {showShort B}\
      {beyondText got B}"

/-- `verifyCostIndex` of a certificate's JSON value. -/
def verifyCostIndexOfJson (j : Json) : Except String VerifiedCostIndex := do
  let cert ← fromJson? (α := CostIndexLit) j
  verifyCostIndex cert

/-- Parse a JSON string and `verifyCostIndex` it. -/
def verifyCostIndexJson (s : String) : Except String VerifiedCostIndex := do
  let j ← Json.parse s
  verifyCostIndexOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingCostIndex

open Englib.Run Englib.Cert

/-- Checks `cost-index` certificates. -/
def checkCostIndex : KindCheck := .json fun j => do
  let V ← verifyCostIndexOfJson j
  pure ("within",
    s!"  ({showShort (CostIndex.updateQ V.C V.I0 V.I1)}; ",
    ["an index matching the kind of work and the region",
      "the index values as published by the issuer named in the project's contract"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cost-index", check := checkCostIndex }]

end Englib.Cert.Kinds.BuildingCostIndex
