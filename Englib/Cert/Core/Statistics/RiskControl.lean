/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic

/-!
# Conformal risk control: a bound on an expected loss (JSON)

A `conformal-risk-control` certificate chooses the parameter of a system (a threshold, a margin)
from its losses on `n` calibration items. `losses` has one row per item and one column per value
of the parameter, the last column the most cautious. Every loss is between 0 and `bound`, does
not grow along its row, and ends at most at `risk`. The chosen column must have

`sum of the column + bound ≤ risk · (n + 1)`,

or be the last one. The claim: the expected loss of a new item at the chosen value is at most
`risk` (arXiv:2208.02814).

```json
{ "kind": "conformal-risk-control", "risk": 0.3, "bound": 1,
  "losses": [[1, 0.5, 0], [0.5, 0, 0], [0, 0, 0], [0.4, 0, 0]], "chosen": 1 }
```

## Main definitions

* `Cert.RiskControlLit`, `Cert.VerifiedRiskControl`, `Cert.verifyRiskControlJson`.

## Main statements

In `Englib.Cert.Core.Statistics.RiskControl.Meaning`:

* `Cert.VerifiedRiskControl.risk_control`: **for exchangeable items, the expected loss of a new
  one at the chosen value of the parameter is at most `risk`**.
* `Cert.VerifiedRiskControl.rule`: the certificate's choice follows the rule of that theorem on
  the certificate's losses.

## Implementation notes

One pass over the losses, in exact fractions.

## Tags

certificate, JSON, conformal risk control, expected loss, false negative rate, machine learning
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) `conformal-risk-control` certificate. -/
structure RiskControlLit where
  /-- Must be `"conformal-risk-control"`. -/
  kind : String
  /-- The bound `α` claimed for the expected loss. -/
  risk : RatLit
  /-- The largest possible loss of an item. -/
  bound : RatLit
  /-- One row per calibration item: its loss at each value of the parameter. -/
  losses : Array (Array RatLit)
  /-- The chosen value, by its position from 0. -/
  chosen : Nat
  /-- The values of the parameter, for the report (optional). -/
  parameters : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- The loss of an item at the value of position `j` (0 outside the row). -/
def lossAt (j : Nat) (row : List Rat) : Rat := row.getD j 0

/-- A list never grows. -/
def fallsB : List Rat → Bool
  | a :: b :: l => decide (b ≤ a) && fallsB (b :: l)
  | _ => true

/-- A row of losses is as the claim needs it: `m + 1` losses that never grow, the first at most
`bound`, the last at least 0 and at most `risk`. -/
def lossRowOk (risk bound : Rat) (m : Nat) (row : List Rat) : Bool :=
  decide (row.length = m + 1) && fallsB row && decide (lossAt 0 row ≤ bound) &&
    decide (0 ≤ lossAt m row) && decide (lossAt m row ≤ risk)

/-- A verified `conformal-risk-control` certificate. -/
structure VerifiedRiskControl where
  /-- The losses, one row per calibration item. -/
  losses : List (List Rat)
  /-- The position of the last value of the parameter. -/
  last : Nat
  /-- The bound `α` of the expected loss. -/
  risk : Rat
  /-- The largest possible loss. -/
  bound : Rat
  /-- The chosen value, by position. -/
  chosen : Nat
  /-- The chosen value itself, when the certificate gives the values. -/
  parameter : Option Rat
  /-- **Proof**: every row is as the claim needs it. -/
  rows : ∀ row ∈ losses, lossRowOk risk bound last row = true
  /-- **Proof**: the chosen value is one of them. -/
  chosen_le : chosen ≤ last
  /-- **Proof**: the losses at the chosen value, with the bound for the new item, add up to at
  most `α (n + 1)`, or the value is the last one. -/
  within : (losses.map (lossAt chosen)).sum + bound ≤ risk * (losses.length + 1) ∨ chosen = last

/-- Why a row is refused, in words. -/
def lossRowError (risk bound : Rat) (m : Nat) (i : Nat) (row : List Rat) : String :=
  if row.length ≠ m + 1 then s!"losses[{i}]: {row.length} losses, and the first row has {m + 1}"
  else if !fallsB row then
    let j := (List.range m).findIdx fun j => decide (lossAt j row < lossAt (j + 1) row)
    s!"losses[{i}]: the loss grows from {showShort (lossAt j row)} at position {j} to \
      {showShort (lossAt (j + 1) row)}: it must never grow along the row"
  else if lossAt 0 row > bound then
    s!"losses[{i}]: the loss {showShort (lossAt 0 row)} is above the bound {showShort bound}"
  else if lossAt m row < 0 then s!"losses[{i}]: the loss {showShort (lossAt m row)} is negative"
  else s!"losses[{i}]: the last loss is {showShort (lossAt m row)}, above the risk \
    {showShort risk}: the last value of the parameter must keep every loss within the risk (add \
    a value that means \"do not use the output\", with loss 0)"

/-- Validate a raw `conformal-risk-control` certificate. -/
def verifyRiskControl (c : RiskControlLit) : Except String VerifiedRiskControl := do
  unless c.kind = "conformal-risk-control" do
    throw s!"kind: expected \"conformal-risk-control\", got \"{c.kind}\""
  checkVector "risk, bound" #[c.risk, c.bound] 2
  if c.losses.isEmpty then throw "losses: give at least one calibration item"
  if let some i := c.losses.findIdx? (·.any (·.den == 0)) then
    throw s!"losses[{i}]: zero denominator"
  let columns := (c.losses.getD 0 #[]).size
  if columns = 0 then throw "losses[0]: give the loss at one value of the parameter at least"
  let m := columns - 1
  let losses := c.losses.toList.map fun r => r.toList.map RatLit.toRat
  let α := c.risk.toRat
  let B := c.bound.toRat
  let j := c.chosen
  if let some p := c.parameters then
    unless p.size = columns do
      throw s!"parameters: {p.size} values for {columns} columns of losses"
    if p.any (·.den == 0) then throw "parameters: zero denominator"
  let parameter := (c.parameters.bind (·[j]?)).map RatLit.toRat
  if hj : j ≤ m then
    if hr : ∀ row ∈ losses, lossRowOk α B m row = true then
      if hw : (losses.map (lossAt j)).sum + B ≤ α * (losses.length + 1) ∨ j = m then
        pure ⟨losses, m, α, B, j, parameter, hr, hj, hw⟩
      else
        let total := (losses.map (lossAt j)).sum
        let first := (List.range m).find? fun k =>
          decide ((losses.map (lossAt k)).sum + B ≤ α * (losses.length + 1))
        throw s!"chosen: at position {j} the {losses.length} losses add up to \
          {showShort total}; with the bound {showShort B} for the new item that is above \
          {showShort α} · ({losses.length} + 1) = {showShort (α * (losses.length + 1))}: the \
          first position allowed is {first.getD m}"
    else
      let bad := losses.zipIdx.find? fun p => !lossRowOk α B m p.1
      throw (match bad with
        | some (row, i) => lossRowError α B m i row
        | none => "losses: refused")
  else throw s!"chosen: position {j}, but the parameter has {columns} values"

/-- `verifyRiskControl` of a certificate's JSON value. -/
def verifyRiskControlOfJson (j : Json) : Except String VerifiedRiskControl := do
  let c ← fromJson? (α := RiskControlLit) j
  verifyRiskControl c

/-- Parse a JSON string and `verifyRiskControl` it. -/
def verifyRiskControlJson (s : String) : Except String VerifiedRiskControl := do
  let j ← Json.parse s
  verifyRiskControlOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreStatisticsRiskControl

open Englib.Run Englib.Cert

/-- Checks `conformal-risk-control` certificates. -/
def checkRiskControl : KindCheck := .json fun j => do
  let V ← verifyRiskControlOfJson j
  let n := V.losses.length
  let mean := (V.losses.map (lossAt V.chosen)).sum / (n : Rat)
  let value := match V.parameter with
    | some p => s!"the parameter {showShort p} (position {V.chosen})"
    | none => s!"the value at position {V.chosen}"
  pure ("bounded",
    s!"  (expected loss of a new item at most {showShort V.risk} with {value}; the mean loss of \
      the {n} calibration items there is {showShort mean}; ",
    ["the calibration items and the items met in use are exchangeable (as independent draws \
        from one population are), and the calibration items were not used to fit the model",
      "for every item, also a new one, the loss is between 0 and the bound, never grows with the \
        parameter, and is at most the risk at its last value",
      "the parameter comes from a rule fixed before the losses were seen, such as the first \
        position allowed (not a value picked after looking at the data)",
      "the bound is for the average loss over calibration sets and new items, not for each item"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "conformal-risk-control", check := checkRiskControl,
    help := "  kind = conformal-risk-control: a parameter chosen on calibration items keeps\n" ++
      "    the expected loss of a new item within a bound\n" }]

end Englib.Cert.Kinds.CoreStatisticsRiskControl
