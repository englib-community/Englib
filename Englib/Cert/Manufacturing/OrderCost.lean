/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Inventory.Defs
public import Englib.Core.Elementary.Sqrt.Defs

/-!
# Order quantity cost certificates (JSON)

An `order-cost` certificate claims that ordering a quantity `Q` at a time costs at most a given
amount per year in ordering and holding (`Englib.Manufacturing.Inventory`): the cost is `D S / Q + H
Q / 2` for the yearly demand `D`, the cost `S` of one order and the holding cost `H` per unit and
year. It is never below `H q`, reached at the economic order quantity `q`.

```json
{ "kind": "order-cost", "demand": {...}, "orderCost": {...}, "holdingCost": {...}, "quantity":
  {...}, "maxCost": {...} }
```

Units: units per year, currency per order, currency per unit and year, units, currency per year.

## Main definitions

* `Cert.OrderCostLit`, `Cert.VerifiedOrderCost`, `Cert.verifyOrderCostJson`.

## Main statements

* `Cert.VerifiedOrderCost.cost_le` (in `Englib.Cert.Manufacturing.OrderCost.Meaning`): **the yearly
  cost is at most the claim**.

## Tags

certificate, JSON, economic order quantity, inventory
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure OrderCostLit where
  /-- Must be `"order-cost"`. -/
  kind : String
  /-- Demand per year. -/
  demand : RatLit
  /-- Cost of one order. -/
  orderCost : RatLit
  /-- Holding cost per unit and year. -/
  holdingCost : RatLit
  /-- Quantity ordered at a time. -/
  quantity : RatLit
  /-- Largest yearly cost claimed. -/
  maxCost : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive quantity and the cost at most the claim. -/
def OrderCostCheck (D S H Q C : Rat) : Prop :=
  0 < Q ∧ Inventory.costQ D S H Q ≤ C

instance (D S H Q C : Rat) : Decidable (OrderCostCheck D S H Q C) := by
  unfold OrderCostCheck; infer_instance

/-- A verified `order-cost` certificate. -/
structure VerifiedOrderCost where
  /-- Demand per year. -/
  D : Rat
  /-- Cost of one order. -/
  S : Rat
  /-- Holding cost per unit and year. -/
  H : Rat
  /-- Quantity ordered at a time. -/
  Q : Rat
  /-- Largest yearly cost claimed. -/
  C : Rat
  /-- **Proof** of the check. -/
  ok : OrderCostCheck D S H Q C
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("demand", D), ("orderCost", S), ("holdingCost", H)]

/-- Validate a raw `order-cost` certificate. -/
def verifyOrderCost (cert : OrderCostLit) : Except String VerifiedOrderCost := do
  unless cert.kind = "order-cost" do
    throw s!"kind: expected \"order-cost\", got \"{cert.kind}\""
  checkVector "data" #[cert.demand, cert.orderCost, cert.holdingCost, cert.quantity, cert.maxCost] 5
  let D := cert.demand.toRat
  let S := cert.orderCost.toRat
  let H := cert.holdingCost.toRat
  let Q := cert.quantity.toRat
  let C := cert.maxCost.toRat
  let hs ← possible? [("demand", D), ("orderCost", S), ("holdingCost", H)]
  if hok : OrderCostCheck D S H Q C then
    pure ⟨D, S, H, Q, C, hok, hs.down⟩
  else
    unless decide (0 < Q) do throw "quantity: must be positive"
    let got := Inventory.costQ D S H Q
    throw s!"cost: {showShort got} per year, above the {showShort C} claimed{beyondText got C}. \
      The best quantity is about {showShort (SqrtBounds.lo (2 * D * S / H))}"

/-- `verifyOrderCost` of a certificate's JSON value. -/
def verifyOrderCostOfJson (j : Json) : Except String VerifiedOrderCost := do
  let cert ← fromJson? (α := OrderCostLit) j
  verifyOrderCost cert

/-- Parse a JSON string and `verifyOrderCost` it. -/
def verifyOrderCostJson (s : String) : Except String VerifiedOrderCost := do
  let j ← Json.parse s
  verifyOrderCostOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingOrderCost

open Englib.Run Englib.Cert

/-- Checks `order-cost` certificates. -/
def checkOrderCost : KindCheck := .json fun j => do
  let V ← verifyOrderCostOfJson j
  pure ("cost-ok",
    s!"  ({showShort (Inventory.costQ V.D V.S V.H V.Q)} per year; ",
    ["steady demand, instant delivery, no shortages and no quantity discounts",
      "the price of the goods themselves is not part of the cost"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "order-cost", check := checkOrderCost }]

end Englib.Cert.Kinds.ManufacturingOrderCost
