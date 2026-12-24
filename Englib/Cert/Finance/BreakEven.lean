/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.BreakEven.Defs

/-!
# Break-even certificates (JSON)

A `break-even` certificate claims that a planned quantity is at or above the break-even quantity,
so the plan makes no loss.

```json
{ "kind": "break-even", "price": {}, "variableCost": {}, "fixedCost": {}, "quantity": {} }
```

Units: any currency per unit for the price and the variable cost, the same currency for the fixed
cost; units of product for the quantity.

## Main definitions

* `Cert.BreakEvenLit`, `Cert.VerifiedBreakEven`, `Cert.verifyBreakEvenJson`.

## Main statements

* `Cert.VerifiedBreakEven.no_loss` (in `Englib.Cert.Finance.BreakEven.Meaning`): **the profit is not
  negative**.

## Tags

certificate, JSON, break-even, profit
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BreakEvenLit where
  /-- Must be `"break-even"`. -/
  kind : String
  /-- Price per unit. -/
  price : RatLit
  /-- Variable cost per unit. -/
  variableCost : RatLit
  /-- Fixed cost. -/
  fixedCost : RatLit
  /-- Planned quantity. -/
  quantity : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `break-even` certificate. -/
structure VerifiedBreakEven where
  /-- Price per unit. -/
  p : Rat
  /-- Variable cost per unit. -/
  v : Rat
  /-- Fixed cost. -/
  F : Rat
  /-- Planned quantity. -/
  q : Rat
  /-- **Proof** of the check. -/
  ok : v < p ∧ BreakEven.quantityQ p v F ≤ q

/-- Validate a raw `break-even` certificate. -/
def verifyBreakEven (c : BreakEvenLit) : Except String VerifiedBreakEven := do
  unless c.kind = "break-even" do throw s!"kind: expected \"break-even\", got \"{c.kind}\""
  checkVector "data" #[c.price, c.variableCost, c.fixedCost, c.quantity] 4
  let p := c.price.toRat
  let v := c.variableCost.toRat
  let F := c.fixedCost.toRat
  let q := c.quantity.toRat
  if h : v < p ∧ BreakEven.quantityQ p v F ≤ q then
    pure ⟨p, v, F, q, h⟩
  else
    unless decide (v < p) do throw "the price must be above the variable cost"
    throw s!"the break-even quantity is {showDecUp (BreakEven.quantityQ p v F) 1}; the plan is {
      showDec q 1}"

/-- `verifyBreakEven` of a certificate's JSON value. -/
def verifyBreakEvenOfJson (j : Json) : Except String VerifiedBreakEven := do
  let c ← fromJson? (α := BreakEvenLit) j
  verifyBreakEven c

/-- Parse a JSON string and `verifyBreakEven` it. -/
def verifyBreakEvenJson (s : String) : Except String VerifiedBreakEven := do
  let j ← Json.parse s
  verifyBreakEvenOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceBreakEven

open Englib.Run Englib.Cert

/-- Checks `break-even` certificates. -/
def checkBreakEven : KindCheck := .json fun j => do
  let V ← verifyBreakEvenOfJson j
  pure ("no-loss",
    s!"  ({V.q} units; ",
    ["prices and costs from the business plan"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "break-even", check := checkBreakEven }]

end Englib.Cert.Kinds.FinanceBreakEven
