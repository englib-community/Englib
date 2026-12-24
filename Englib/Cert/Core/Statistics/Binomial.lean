/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Statistics.Binomial.Defs

/-!
# Failure probability bound certificates (JSON)

A `failure-probability-bound` certificate: `n` independent trials (tests, demands, missions) with
`k` failures, a bound `pᵤ` on the failure probability and a risk `α`. The claim: at most `k`
failures in `n` trials has probability at most `α` for every failure probability `p ≥ pᵤ`, so
the result of the tests rejects every such `p` at level `α`: `pᵤ` is an upper confidence bound
on the failure probability at level `1 − α` (the one-sided Clopper–Pearson bound when it is the
least such value; a larger `pᵤ` is also a valid, more cautious, bound). With no failure this is
the zero-failure test: `(1 − pᵤ)^n ≤ α`.

```json
{ "kind": "failure-probability-bound", "trials": 59, "failures": 0, "bound": 0.05,
  "risk": 0.05 }
```

## Main definitions

* `Cert.FailureProbabilityBoundLit`, `Cert.VerifiedFailureProbabilityBound`,
  `Cert.verifyFailureProbabilityBoundJson`.

## Main statements

In `Englib.Cert.Core.Statistics.Binomial.Meaning`:

* `Cert.VerifiedFailureProbabilityBound.rejects`: **for every failure probability `p ≥ pᵤ`, at
  most `k` failures in `n` trials has probability at most `α`** (Mathlib's binomial
  distribution).

## Implementation notes

One exact sum of `k + 1` terms. The trials must be independent and alike, with one failure
probability (the binomial model): that is evidence, not proved.

## Tags

certificate, JSON, reliability demonstration, zero failure test, confidence bound,
Clopper–Pearson
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FailureProbabilityBoundLit where
  /-- Must be `"failure-probability-bound"`. -/
  kind : String
  /-- Number of independent trials `n`. -/
  trials : Nat
  /-- Number of failures observed `k` (at most `n`). -/
  failures : Nat
  /-- The claimed bound `pᵤ` on the failure probability, between 0 and 1. -/
  bound : RatLit
  /-- The risk `α`, between 0 and 1: the confidence level is `1 − α`. -/
  risk : RatLit
  deriving FromJson, ToJson, Repr

/-- The data of a verified certificate. -/
structure FailureProbabilityBoundData where
  /-- Number of trials. -/
  trials : Nat
  /-- Number of failures. -/
  failures : Nat
  /-- The bound `pᵤ`. -/
  bound : Rat
  /-- The risk `α`. -/
  risk : Rat

/-- A verified `failure-probability-bound` certificate. -/
structure VerifiedFailureProbabilityBound where
  /-- The data. -/
  data : FailureProbabilityBoundData
  /-- **Proof**: `0 ≤ pᵤ ≤ 1`. -/
  bound_mem : 0 ≤ data.bound ∧ data.bound ≤ 1
  /-- **Proof**: at most `k` failures has probability at most `α` at `pᵤ`. -/
  tail : Statistics.binomCdf data.trials data.failures data.bound ≤ data.risk

/-- Validate a raw `failure-probability-bound` certificate. -/
def verifyFailureProbabilityBound (c : FailureProbabilityBoundLit) :
    Except String VerifiedFailureProbabilityBound := do
  unless c.kind = "failure-probability-bound" do
    throw s!"kind: expected \"failure-probability-bound\", got \"{c.kind}\""
  checkVector "bound, risk" #[c.bound, c.risk] 2
  let d : FailureProbabilityBoundData :=
    ⟨c.trials, c.failures, c.bound.toRat, c.risk.toRat⟩
  unless d.failures ≤ d.trials do
    throw s!"failures: {d.failures} failures in {d.trials} trials"
  unless decide (0 < d.risk ∧ d.risk < 1) do
    throw s!"risk: {showShort d.risk} must be between 0 and 1 (the confidence level is 1 − risk)"
  if hb : 0 ≤ d.bound ∧ d.bound ≤ 1 then
    let P := Statistics.binomCdf d.trials d.failures d.bound
    if ht : P ≤ d.risk then pure ⟨d, hb, ht⟩
    else
      throw s!"with a failure probability of {showShort d.bound}, at most {d.failures} \
        failures in {d.trials} trials has probability {showShort P}, above the risk \
        {showShort d.risk}: the tests do not show that the failure probability is at most \
        {showShort d.bound} (a larger bound, or more trials, may)"
  else throw s!"bound: {showShort d.bound} must be between 0 and 1"

/-- `verifyFailureProbabilityBound` of a certificate's JSON value. -/
def verifyFailureProbabilityBoundOfJson (j : Json) :
    Except String VerifiedFailureProbabilityBound := do
  let c ← fromJson? (α := FailureProbabilityBoundLit) j
  verifyFailureProbabilityBound c

/-- Parse a JSON string and `verifyFailureProbabilityBound` it. -/
def verifyFailureProbabilityBoundJson (s : String) :
    Except String VerifiedFailureProbabilityBound := do
  let j ← Json.parse s
  verifyFailureProbabilityBoundOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreStatisticsBinomial

open Englib.Run Englib.Cert

/-- Checks `failure-probability-bound` certificates. -/
def checkFailureProbabilityBound : KindCheck := .json fun j => do
  let V ← verifyFailureProbabilityBoundOfJson j
  let d := V.data
  pure ("bounded",
    s!"  (failure probability at most {showShort d.bound} at confidence \
      {showShort (1 - d.risk)}: {d.failures} failures in {d.trials} trials has probability at \
      most {showShort d.risk} for every larger failure probability; ",
    ["the trials are independent and alike, with one failure probability (the binomial \
       model), and represent the conditions of use",
      "every trial counted, and every failure among them (no trial left out after the fact)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "failure-probability-bound", check := checkFailureProbabilityBound }]

end Englib.Cert.Kinds.CoreStatisticsBinomial
