/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.ExpectedLoss.Defs

/-!
# Expected credit loss certificates (JSON)

An `expected-loss` certificate claims that a loan's expected loss is at most an amount, and so with
any lower probability of default (`Englib.Finance.ExpectedLoss`): `PD · LGD · EAD`.

```json
{ "kind": "expected-loss", "probability": {...}, "lossGivenDefault": {...}, "exposure": {...},
  "maxLoss": {...} }
```

Units: probabilities and shares as fractions, one currency.

## Main definitions

* `Cert.ExpectedLossLit`, `Cert.VerifiedExpectedLoss`, `Cert.verifyExpectedLossJson`.

## Main statements

* `Cert.VerifiedExpectedLoss.within` (in `Englib.Cert.Finance.ExpectedLoss.Meaning`): **the expected
  loss is at most the claim**.

## Tags

certificate, JSON, credit risk, expected loss, probability of default
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ExpectedLossLit where
  /-- Must be `"expected-loss"`. -/
  kind : String
  /-- Probability of default. -/
  probability : RatLit
  /-- Loss given default. -/
  lossGivenDefault : RatLit
  /-- Exposure at default. -/
  exposure : RatLit
  /-- Largest expected loss claimed. -/
  maxLoss : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `LGD · EAD ≥ 0` and the expected loss at most the claim. -/
def ExpectedLossCheck (pd lgd ead L : Rat) : Prop :=
  0 ≤ lgd * ead ∧ ExpectedLoss.lossQ pd lgd ead ≤ L

instance (pd lgd ead L : Rat) : Decidable (ExpectedLossCheck pd lgd ead L) := by
  unfold ExpectedLossCheck; infer_instance

/-- A verified `expected-loss` certificate. -/
structure VerifiedExpectedLoss where
  /-- Probability of default. -/
  pd : Rat
  /-- Loss given default. -/
  lgd : Rat
  /-- Exposure at default. -/
  ead : Rat
  /-- Largest expected loss claimed. -/
  L : Rat
  /-- **Proof** of the check. -/
  ok : ExpectedLossCheck pd lgd ead L
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("exposure", ead)] [("probability", pd), ("lossGivenDefault", lgd)]

/-- Validate a raw `expected-loss` certificate. -/
def verifyExpectedLoss (cert : ExpectedLossLit) : Except String VerifiedExpectedLoss := do
  unless cert.kind = "expected-loss" do
    throw s!"kind: expected \"expected-loss\", got \"{cert.kind}\""
  checkVector "data" #[cert.probability, cert.lossGivenDefault, cert.exposure, cert.maxLoss] 4
  let pd := cert.probability.toRat
  let lgd := cert.lossGivenDefault.toRat
  let ead := cert.exposure.toRat
  let L := cert.maxLoss.toRat
  let hs ← possible? [("exposure", ead)] [("probability", pd), ("lossGivenDefault", lgd)]
  if hok : ExpectedLossCheck pd lgd ead L then
    pure ⟨pd, lgd, ead, L, hok, hs.down⟩
  else
    unless decide (0 ≤ lgd * ead) do
      throw "lossGivenDefault, exposure: their product must not be negative"
    let got := ExpectedLoss.lossQ pd lgd ead
    throw s!"expected loss: {showShort got}, above the {showShort L} claimed{beyondText got L}"

/-- `verifyExpectedLoss` of a certificate's JSON value. -/
def verifyExpectedLossOfJson (j : Json) : Except String VerifiedExpectedLoss := do
  let cert ← fromJson? (α := ExpectedLossLit) j
  verifyExpectedLoss cert

/-- Parse a JSON string and `verifyExpectedLoss` it. -/
def verifyExpectedLossJson (s : String) : Except String VerifiedExpectedLoss := do
  let j ← Json.parse s
  verifyExpectedLossOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceExpectedLoss

open Englib.Run Englib.Cert

/-- Checks `expected-loss` certificates. -/
def checkExpectedLoss : KindCheck := .json fun j => do
  let V ← verifyExpectedLossOfJson j
  pure ("within",
    s!"  (expected loss {showShort (ExpectedLoss.lossQ V.pd V.lgd V.ead)}; ",
    ["the probability, the loss given default and the exposure come from the lender's models",
      "an expected value: capital for unexpected losses follows the regulator's own rules"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "expected-loss", check := checkExpectedLoss }]

end Englib.Cert.Kinds.FinanceExpectedLoss
