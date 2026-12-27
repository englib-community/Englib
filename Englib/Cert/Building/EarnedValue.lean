/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.EarnedValue.Defs

/-!
# Earned value forecast certificates (JSON)

An `earned-value` certificate claims that a project's forecast cost at completion stays within a cap
(`Englib.Building.EarnedValue`): with the budget `B`, the value earned `V` and the actual cost `C`
so far, the forecast is `B C / V`, above the budget exactly when the cost so far is above the value
earned.

```json
{ "kind": "earned-value", "budget": {...}, "earned": {...}, "actual": {...}, "cap": {...} }
```

Units: one currency.

## Main definitions

* `Cert.EarnedValueLit`, `Cert.VerifiedEarnedValue`, `Cert.verifyEarnedValueJson`.

## Main statements

* `Cert.VerifiedEarnedValue.forecast_le` (in `Englib.Cert.Building.EarnedValue.Meaning`): **the
  forecast is within the cap**.

## Tags

certificate, JSON, earned value, cost forecast, project control
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EarnedValueLit where
  /-- Must be `"earned-value"`. -/
  kind : String
  /-- Budget at completion. -/
  budget : RatLit
  /-- Value earned so far. -/
  earned : RatLit
  /-- Actual cost so far. -/
  actual : RatLit
  /-- Largest forecast claimed. -/
  cap : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive budget and earned value, and `B C / V ≤ cap`. -/
def EarnedValueCheck (B EV AC cap : Rat) : Prop :=
  0 < B ∧ 0 < EV ∧ EarnedValue.estimateQ B EV AC ≤ cap

instance (B EV AC cap : Rat) : Decidable (EarnedValueCheck B EV AC cap) := by
  unfold EarnedValueCheck; infer_instance

/-- A verified `earned-value` certificate. -/
structure VerifiedEarnedValue where
  /-- Budget at completion. -/
  B : Rat
  /-- Value earned so far. -/
  EV : Rat
  /-- Actual cost so far. -/
  AC : Rat
  /-- Largest forecast claimed. -/
  cap : Rat
  /-- **Proof** of the check. -/
  ok : EarnedValueCheck B EV AC cap
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("actual", AC)]

/-- Validate a raw `earned-value` certificate. -/
def verifyEarnedValue (cert : EarnedValueLit) : Except String VerifiedEarnedValue := do
  unless cert.kind = "earned-value" do
    throw s!"kind: expected \"earned-value\", got \"{cert.kind}\""
  checkVector "data" #[cert.budget, cert.earned, cert.actual, cert.cap] 4
  let B := cert.budget.toRat
  let EV := cert.earned.toRat
  let AC := cert.actual.toRat
  let cap := cert.cap.toRat
  let hs ← possible? [("actual", AC)]
  if hok : EarnedValueCheck B EV AC cap then
    pure ⟨B, EV, AC, cap, hok, hs.down⟩
  else
    unless decide (0 < B ∧ 0 < EV) do throw "budget, earned: must be positive"
    let got := EarnedValue.estimateQ B EV AC
    throw s!"forecast: {showShort got} at completion, above the cap of {showShort cap}\
      {beyondText got cap}"

/-- `verifyEarnedValue` of a certificate's JSON value. -/
def verifyEarnedValueOfJson (j : Json) : Except String VerifiedEarnedValue := do
  let cert ← fromJson? (α := EarnedValueLit) j
  verifyEarnedValue cert

/-- Parse a JSON string and `verifyEarnedValue` it. -/
def verifyEarnedValueJson (s : String) : Except String VerifiedEarnedValue := do
  let j ← Json.parse s
  verifyEarnedValueOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingEarnedValue

open Englib.Run Englib.Cert

/-- Checks `earned-value` certificates. -/
def checkEarnedValue : KindCheck := .json fun j => do
  let V ← verifyEarnedValueOfJson j
  pure ("within-cap",
    s!"  (forecast {showShort (EarnedValue.estimateQ V.B V.EV V.AC)}; ",
    ["the cost performance so far holds to the end",
      "earned value measured against the approved baseline"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "earned-value", check := checkEarnedValue }]

end Englib.Cert.Kinds.BuildingEarnedValue
