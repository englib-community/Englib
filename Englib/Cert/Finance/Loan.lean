/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.Loan.Defs

/-!
# Loan certificates (JSON)

A `loan` certificate claims that equal payments repay a loan within a number of periods.

```json
{ "kind": "loan", "amount": {}, "rate": {}, "periods": 240, "payment": {} }
```

Units: money, rate per period (for example 1/300 per month), periods, money. Fixed rate, payments at
the end of each period, no fees.

## Main definitions

* `Cert.LoanLit`, `Cert.VerifiedLoan`, `Cert.verifyLoanJson`.

## Main statements

* `Cert.VerifiedLoan.repaid` (in `Englib.Cert.Finance.Loan.Meaning`): **after the last payment
  nothing is owed**.

## Tags

certificate, JSON, loan, mortgage, annuity
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LoanLit where
  /-- Must be `"loan"`. -/
  kind : String
  /-- Amount borrowed. -/
  amount : RatLit
  /-- Interest rate per period. -/
  rate : RatLit
  /-- Number of payments. -/
  periods : Nat
  /-- Payment per period. -/
  payment : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified loan certificate. -/
structure VerifiedLoan where
  /-- Amount. -/
  L : Rat
  /-- Rate. -/
  r : Rat
  /-- Periods. -/
  n : Nat
  /-- Payment. -/
  a : Rat
  /-- **Proof** of the check. -/
  ok : 0 < r ∧ 0 < n ∧ Loan.paymentQ L r n ≤ a

/-- Validate a raw `loan` certificate. -/
def verifyLoan (c : LoanLit) : Except String VerifiedLoan := do
  unless c.kind = "loan" do throw s!"kind: expected \"loan\", got \"{c.kind}\""
  checkVector "data" #[c.amount, c.rate, c.payment] 3
  let L := c.amount.toRat
  let r := c.rate.toRat
  let n := c.periods
  let a := c.payment.toRat
  if h : 0 < r ∧ 0 < n ∧ Loan.paymentQ L r n ≤ a then pure ⟨L, r, n, a, h⟩
  else
    unless decide (0 < r) do throw "rate: must be positive"
    unless 0 < n do throw "periods: must be at least 1"
    throw s!"a payment of {showDec a 2} does not repay the loan in {n} periods; at least \
      {showDecUp (Loan.paymentQ L r n) 2} is needed"

/-- `verifyLoan` of a certificate's JSON value. -/
def verifyLoanOfJson (j : Json) : Except String VerifiedLoan := do
  let c ← fromJson? (α := LoanLit) j
  verifyLoan c

/-- Parse a JSON string and `verifyLoan` it. -/
def verifyLoanJson (s : String) : Except String VerifiedLoan := do
  let j ← Json.parse s
  verifyLoanOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceLoan

open Englib.Run Englib.Cert

/-- Checks `loan` certificates. -/
def checkLoan : KindCheck := .json fun j => do
  let V ← verifyLoanOfJson j
  pure ("repaid",
    s!"  ({V.n} payments; ",
    ["loan contract"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "loan", check := checkLoan }]

end Englib.Cert.Kinds.FinanceLoan
