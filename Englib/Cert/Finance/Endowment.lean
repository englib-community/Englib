/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.Endowment.Defs

/-!
# Endowment spending certificates (JSON)

An `endowment-spending` certificate claims that a fund growing by `g` a year and spending a share
`s` of its value each year keeps its value (`Englib.Finance.Endowment`): after one year it is
`V (1 + g)(1 − s)`, so it keeps its value exactly when `(1 + g)(1 − s) ≥ 1`.

```json
{ "kind": "endowment-spending", "growth": {...}, "spending": {...} }
```

Units: fractions a year.

## Main definitions

* `Cert.EndowmentLit`, `Cert.VerifiedEndowment`, `Cert.verifyEndowmentJson`.

## Main statements

* `Cert.VerifiedEndowment.keeps` (in `Englib.Cert.Finance.Endowment.Meaning`): **the fund keeps its
  value after any number of years**.

## Tags

certificate, JSON, endowment, spending rule
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EndowmentLit where
  /-- Must be `"endowment-spending"`. -/
  kind : String
  /-- Return a year (a fraction). -/
  growth : RatLit
  /-- Share spent each year. -/
  spending : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the value kept each year. -/
def EndowmentCheck (g : Rat) (s : Rat) : Prop :=
  1 ≤ (1 + g) * (1 - s)

instance (g : Rat) (s : Rat) : Decidable (EndowmentCheck g s) := by
  unfold EndowmentCheck; infer_instance

/-- A verified `endowment-spending` certificate. -/
structure VerifiedEndowment where
  /-- Return a year (a fraction). -/
  g : Rat
  /-- Share spent each year. -/
  s : Rat
  /-- **Proof** of the check. -/
  ok : EndowmentCheck g s
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("spending", s)]

/-- Validate a raw `endowment-spending` certificate. -/
def verifyEndowment (c : EndowmentLit) : Except String VerifiedEndowment := do
  unless c.kind = "endowment-spending" do
    throw s!"kind: expected \"endowment-spending\", got \"{c.kind}\""
  checkVector "data" #[c.growth, c.spending] 2
  let g := c.growth.toRat
  let s := c.spending.toRat
  let hs ← possible? [] [("spending", s)]
  if h : EndowmentCheck g s then
    pure ⟨g, s, h, hs.down⟩
  else
    let f := (1 + g) * (1 - s)
    let most := 1 - 1 / (1 + g)
    throw s!"spending: each year the fund is multiplied by {showShort f}, below 1, so it shrinks. \
      With a return of {showShort (g * 100)}% at most {showShort (most * 100)}% can be spent"

/-- `verifyEndowment` of a certificate's JSON value. -/
def verifyEndowmentOfJson (j : Json) : Except String VerifiedEndowment := do
  let c ← fromJson? (α := EndowmentLit) j
  verifyEndowment c

/-- Parse a JSON string and `verifyEndowment` it. -/
def verifyEndowmentJson (s : String) : Except String VerifiedEndowment := do
  let j ← Json.parse s
  verifyEndowmentOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceEndowment

open Englib.Run Englib.Cert

/-- Checks `endowment-spending` certificates. -/
def checkEndowment : KindCheck := .json fun j => do
  let V ← verifyEndowmentOfJson j
  pure ("value-kept",
    s!"  (×{showShort ((1 + V.g) * (1 - V.s))} a year; ",
    ["a constant return every year: real returns vary, and a bad year can cut the fund",
      "the return net of fees and of inflation if the value is meant in real terms"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "endowment-spending", check := checkEndowment }]

end Englib.Cert.Kinds.FinanceEndowment
