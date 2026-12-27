/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.DiscountedCashFlow.Defs

/-!
# Cash-flow certificates (JSON)

A `cash-flow` certificate states rational cash flows `c 0, …, c (n−1)`
(end of each period, `c 0` today) and optionally a discount rate `r` and an
IRR bracket `[lo, hi]`:

```json
{ "kind": "cash-flow", "cashflows": [...],
  "discountRate": {...}, "irrBracket": [{...}, {...}] }
```

The checker computes `NPV(r)` exactly, and for a bracket verifies
`−1 < lo < hi` and `NPV(lo) > 0 > NPV(hi)`: an IRR exists in `(lo, hi)`. It
also decides whether the cash flows are conventional (an outlay, then
non-negative cash flows), in which case the IRR is unique.

## Main definitions

* `Cert.CashFlowLit`, `Cert.VerifiedCashFlow`, `Cert.verifyCashFlowJson`.

## Main statements

* `Cert.VerifiedCashFlow.irr_exists` (in `Englib.Cert.Finance.CashFlow.Meaning`): an IRR lies in the
  certified bracket.
* `Cert.VerifiedCashFlow.irr_unique` (in `Englib.Cert.Finance.CashFlow.Meaning`): for conventional
  cash flows it is the
  only IRR above `−1`.
* `Cert.VerifiedCashFlow.npv_pos_of_le_lo` (in `Englib.Cert.Finance.CashFlow.Meaning`): for
  conventional cash flows, any
  discount rate in `(−1, lo]` gives a positive NPV.

## Tags

certificate, net present value, internal rate of return, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) cash-flow certificate. -/
structure CashFlowLit where
  /-- Must be `"cash-flow"`. -/
  kind : String
  /-- Cash flows at the ends of periods `0, 1, …`. -/
  cashflows : Array RatLit
  /-- Optional discount rate (e.g. `1/25` for 4 %). -/
  discountRate : Option RatLit := none
  /-- Optional IRR bracket `[lo, hi]`. -/
  irrBracket : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- A verified cash-flow certificate. -/
structure VerifiedCashFlow where
  /-- Number of periods. -/
  n : Nat
  /-- Cash flows. -/
  cf : Fin n → Rat
  /-- The discount rate, if given (its NPV is `npv rate cf`, exact). -/
  rate : Option Rat
  /-- The IRR bracket, if given. -/
  bracket : Option (Rat × Rat)
  /-- **Proof** of the bracket conditions. -/
  bracket_spec : ∀ lo hi, bracket = some (lo, hi) →
    -1 < lo ∧ lo < hi ∧ 0 < npvQ lo cf ∧ npvQ hi cf < 0
  /-- Whether the cash flows are conventional. -/
  conventional : Bool
  /-- **Proof** when `conventional = true`. -/
  conventional_spec : conventional = true → ConventionalQ cf

section Parse

/-- Validate a raw cash-flow certificate. -/
def verifyCashFlow (c : CashFlowLit) : Except String VerifiedCashFlow := do
  unless c.kind = "cash-flow" do throw s!"kind: expected \"cash-flow\", got \"{c.kind}\""
  let n := c.cashflows.size
  if n = 0 then throw "cashflows: at least one cash flow is needed"
  checkVector "cashflows" c.cashflows n
  let cf : Fin n → Rat := fun t => vecEntry c.cashflows t
  let rate ← match c.discountRate with
    | none => pure none
    | some r => do
      if r.den = 0 then throw "discountRate: zero denominator"
      unless decide (-1 < r.toRat) do throw "discountRate must be > -1"
      pure (some r.toRat)
  let conv := decide (ConventionalQ cf)
  have hconv : conv = true → ConventionalQ cf := fun h => of_decide_eq_true h
  match c.irrBracket with
  | none => pure ⟨n, cf, rate, none, fun _ _ h => by simp at h, conv, hconv⟩
  | some b =>
    checkVector "irrBracket" b 2
    let lo := vecEntry b 0
    let hi := vecEntry b 1
    unless decide (-1 < lo ∧ lo < hi) do throw "irrBracket: need -1 < lo < hi"
    unless decide (0 < npvQ lo cf) do throw s!"irrBracket: NPV(lo) = {npvQ lo cf} is not > 0"
    unless decide (npvQ hi cf < 0) do throw s!"irrBracket: NPV(hi) = {npvQ hi cf} is not < 0"
    if h : -1 < lo ∧ lo < hi ∧ 0 < npvQ lo cf ∧ npvQ hi cf < 0 then
      pure ⟨n, cf, rate, some (lo, hi), fun lo' hi' e => by
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact h, conv, hconv⟩
    else throw "certificate invalid (bracket)"

/-- `verifyCashFlow` of a certificate's JSON value. -/
def verifyCashFlowOfJson (j : Json) : Except String VerifiedCashFlow := do
  let c ← fromJson? (α := CashFlowLit) j
  verifyCashFlow c

/-- Parse a JSON string and `verifyCashFlow` it. -/
def verifyCashFlowJson (s : String) : Except String VerifiedCashFlow := do
  let j ← Json.parse s
  verifyCashFlowOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceCashFlow

open Englib.Run Englib.Cert

/-- Checks `cash-flow` certificates. -/
def checkCashFlow : KindCheck := .custom fun kind contents report => do
  match verifyCashFlowJson contents with
  | .ok V =>
    let verdict := if V.bracket.isSome then "irr-bracketed" else "npv"
    let npvS := V.rate.map fun r => toString (Englib.npvQ r V.cf)
    let brS := V.bracket.map fun (lo, hi) => s!"[{lo}, {hi}]"
    report true ([("kind", toJson kind), ("verdict", toJson verdict),
      ("periods", toJson V.n), ("conventional", toJson V.conventional)] ++
      (npvS.map fun v => [("npv", toJson v)]).getD [] ++
      (if V.rate.any fun r => Englib.npvQ r V.cf < 0 then
        [("badNews", toJson "the net present value is negative: the project loses money")]
        else []) ++
      (brS.map fun b => [("irrBracket", toJson b)]).getD [])
      (s!"  ({verdict}:" ++
        (match V.rate, npvS with
          | some r, some v => s!" NPV at {r} = {v} (exact);" | _, _ => "") ++
        (match brS with
          | some b => s!" an IRR lies in {b}" ++
            (if V.conventional then " and is unique (conventional cash flows);" else ";")
          | none => "") ++
        s!" periods = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cash-flow", check := checkCashFlow }]

end Englib.Cert.Kinds.FinanceCashFlow
