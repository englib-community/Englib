/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.Parity.Defs

/-!
# Forward exchange rate certificates (JSON)

A `forward-rate` certificate claims that the forward exchange rate given by interest rate parity
lies in a range (`Englib.Finance.Parity`): with the spot rate `S` and the interest rates `i` at home
and `j` abroad over the period, the forward rate is `S (1 + i) / (1 + j)`, and at that rate
investing at home or abroad gives the same.

```json
{ "kind": "forward-rate", "spot": {...}, "homeRate": {...}, "foreignRate": {...}, "low": {...},
  "high": {...} }
```

Units: home currency per unit of foreign currency; the rates are fractions for the period.

## Main definitions

* `Cert.ForwardRateLit`, `Cert.VerifiedForwardRate`, `Cert.verifyForwardRateJson`.

## Main statements

* `Cert.VerifiedForwardRate.parity` (in `Englib.Cert.Finance.ForwardRate.Meaning`): **the forward
  rate is in the range**, and at it investing
  abroad gives the same as at home.

## Tags

certificate, JSON, interest rate parity, forward exchange rate
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ForwardRateLit where
  /-- Must be `"forward-rate"`. -/
  kind : String
  /-- Spot rate. -/
  spot : RatLit
  /-- Interest rate at home for the period. -/
  homeRate : RatLit
  /-- Interest rate abroad for the period. -/
  foreignRate : RatLit
  /-- Lowest forward rate claimed. -/
  low : RatLit
  /-- Highest forward rate claimed. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive spot and growth factors, and the forward rate in `[lo, hi]`. -/
def ForwardRateCheck (S i j lo hi : Rat) : Prop :=
  0 < S ∧ 0 < 1 + j ∧ lo ≤ Parity.forwardQ S i j ∧ Parity.forwardQ S i j ≤ hi

instance (S i j lo hi : Rat) : Decidable (ForwardRateCheck S i j lo hi) := by
  unfold ForwardRateCheck; infer_instance

/-- A verified `forward-rate` certificate. -/
structure VerifiedForwardRate where
  /-- Spot rate. -/
  S : Rat
  /-- Interest rate at home for the period. -/
  i : Rat
  /-- Interest rate abroad for the period. -/
  j : Rat
  /-- Lowest forward rate claimed. -/
  lo : Rat
  /-- Highest forward rate claimed. -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : ForwardRateCheck S i j lo hi

/-- Validate a raw `forward-rate` certificate. -/
def verifyForwardRate (c : ForwardRateLit) : Except String VerifiedForwardRate := do
  unless c.kind = "forward-rate" do
    throw s!"kind: expected \"forward-rate\", got \"{c.kind}\""
  checkVector "data" #[c.spot, c.homeRate, c.foreignRate, c.low, c.high] 5
  let S := c.spot.toRat
  let i := c.homeRate.toRat
  let j := c.foreignRate.toRat
  let lo := c.low.toRat
  let hi := c.high.toRat
  if h : ForwardRateCheck S i j lo hi then
    pure ⟨S, i, j, lo, hi, h⟩
  else
    unless decide (0 < S) do throw "spot: must be positive"
    unless decide (0 < 1 + j) do throw "foreignRate: must be above -1"
    throw s!"forward rate: {showShort (Parity.forwardQ S i j)}, outside {showShort lo} to \
      {showShort hi}"

/-- `verifyForwardRate` of a certificate's JSON value. -/
def verifyForwardRateOfJson (j : Json) : Except String VerifiedForwardRate := do
  let c ← fromJson? (α := ForwardRateLit) j
  verifyForwardRate c

/-- Parse a JSON string and `verifyForwardRate` it. -/
def verifyForwardRateJson (s : String) : Except String VerifiedForwardRate := do
  let j ← Json.parse s
  verifyForwardRateOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceForwardRate

open Englib.Run Englib.Cert

/-- Checks `forward-rate` certificates. -/
def checkForwardRate : KindCheck := .json fun j => do
  let V ← verifyForwardRateOfJson j
  pure ("in-range",
    s!"  (forward {showShort (Parity.forwardQ V.S V.i V.j)}; ",
    ["covered interest parity: no transaction costs, no limits on moving capital",
      "both rates for the same period, risk-free"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "forward-rate", check := checkForwardRate }]

end Englib.Cert.Kinds.FinanceForwardRate
