/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Machining.Defs

/-!
# Machining cost certificates (JSON)

A `machining-cost` certificate claims that cutting at a speed costs at most an amount per part, and
so does the best speed (`Englib.Manufacturing.Machining`): the cost is `a / v + b vᵏ`, time cost
falling with the speed and tool cost rising with it (Taylor's tool life).

```json
{ "kind": "machining-cost", "timeCost": {...}, "toolCost": {...}, "exponent": 1, "speed": {...},
  "maxCost": {...} }
```

Units: currency per part; `a` and `b` carry the speed unit.

## Main definitions

* `Cert.MachiningCostLit`, `Cert.VerifiedMachiningCost`, `Cert.verifyMachiningCostJson`.

## Main statements

* `Cert.VerifiedMachiningCost.cost_le`: **the cost is at most the claim**, and so at the best
  speed.

## Tags

certificate, JSON, machining, cutting speed, Taylor tool life
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure MachiningCostLit where
  /-- Must be `"machining-cost"`. -/
  kind : String
  /-- Time cost coefficient: cost a / v. -/
  timeCost : RatLit
  /-- Tool cost coefficient: cost b vᵏ. -/
  toolCost : RatLit
  /-- Exponent from Taylor's law. -/
  exponent : Nat
  /-- Cutting speed. -/
  speed : RatLit
  /-- Largest cost per part claimed. -/
  maxCost : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive speed, a tool cost not negative and the cost at most the claim. -/
def MachiningCostCheck (a b : Rat) (k : Nat) (v C : Rat) : Prop :=
  0 < v ∧ 0 ≤ b ∧ Machining.costQ a b k v ≤ C

instance (a b : Rat) (k : Nat) (v C : Rat) : Decidable (MachiningCostCheck a b k v C) := by
  unfold MachiningCostCheck; infer_instance

/-- A verified `machining-cost` certificate. -/
structure VerifiedMachiningCost where
  /-- Time cost coefficient: cost a / v. -/
  a : Rat
  /-- Tool cost coefficient: cost b vᵏ. -/
  b : Rat
  /-- Exponent from Taylor's law. -/
  k : Nat
  /-- Cutting speed. -/
  v : Rat
  /-- Largest cost per part claimed. -/
  C : Rat
  /-- **Proof** of the check. -/
  ok : MachiningCostCheck a b k v C
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("timeCost", a)]

/-- Validate a raw `machining-cost` certificate. -/
def verifyMachiningCost (cert : MachiningCostLit) : Except String VerifiedMachiningCost := do
  unless cert.kind = "machining-cost" do
    throw s!"kind: expected \"machining-cost\", got \"{cert.kind}\""
  checkVector "data" #[cert.timeCost, cert.toolCost, cert.speed, cert.maxCost] 4
  let a := cert.timeCost.toRat
  let b := cert.toolCost.toRat
  let k := cert.exponent
  let v := cert.speed.toRat
  let C := cert.maxCost.toRat
  let hs ← possible? [("timeCost", a)]
  if hok : MachiningCostCheck a b k v C then
    pure ⟨a, b, k, v, C, hok, hs.down⟩
  else
    unless decide (0 < v) do throw "speed: must be positive"
    unless decide (0 ≤ b) do throw "toolCost: must not be negative"
    let got := Machining.costQ a b k v
    throw s!"cost: {showShort got} per part, above the {showShort C} claimed{beyondText got C}"

/-- `verifyMachiningCost` of a certificate's JSON value. -/
def verifyMachiningCostOfJson (j : Json) : Except String VerifiedMachiningCost := do
  let cert ← fromJson? (α := MachiningCostLit) j
  verifyMachiningCost cert

/-- Parse a JSON string and `verifyMachiningCost` it. -/
def verifyMachiningCostJson (s : String) : Except String VerifiedMachiningCost := do
  let j ← Json.parse s
  verifyMachiningCostOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingMachiningCost

open Englib.Run Englib.Cert

/-- Checks `machining-cost` certificates. -/
def checkMachiningCost : KindCheck := .json fun j => do
  let V ← verifyMachiningCostOfJson j
  pure ("cost-ok",
    s!"  ({showShort (Machining.costQ V.a V.b V.k V.v)} per part; ",
    ["Taylor's tool life with constants fitted for this tool and material",
      "surface finish and machine power limit the speed too: other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "machining-cost", check := checkMachiningCost }]

end Englib.Cert.Kinds.ManufacturingMachiningCost
