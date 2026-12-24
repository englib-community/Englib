/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Statistics.Poisson.Defs

/-!
# Failure rate bound certificates (JSON)

A `failure-rate-bound` certificate: an exposure `T` (operating hours, kilometres, demands; any
unit, the rate is per that unit) during which `k` failures occurred, a bound `λᵤ` on the failure
rate and a risk `α`. The claim: at most `k` failures in `T` has probability at most `α` for
every constant failure rate `λ ≥ λᵤ` (the Poisson model, mean `λ T`), so the observation
rejects every such rate at level `α`: `λᵤ` is an upper confidence bound on the rate at level
`1 − α`, and `1 / λᵤ` a lower bound on the mean time between failures. With no failure the
check is `e^{−λᵤ T} ≤ α`.

```json
{ "kind": "failure-rate-bound", "exposure": 50000, "failures": 0, "bound": 0.00004606,
  "risk": 0.1 }
```

## Main definitions

* `Cert.FailureRateBoundLit`, `Cert.VerifiedFailureRateBound`, `Cert.verifyFailureRateBoundJson`.

## Main statements

In `Englib.Cert.Core.Statistics.Poisson.Meaning`:

* `Cert.VerifiedFailureRateBound.rejects`: **for every failure rate `λ ≥ λᵤ`, at most `k`
  failures in the exposure has probability at most `α`** (Mathlib's Poisson distribution).

## Implementation notes

`e^{−λᵤ T}` is bounded above with `ExpBounds.expHiQ` (certified, relative error about `10⁻¹⁵`),
times the exact sum `Σ_{i ≤ k} (λᵤ T)ⁱ / i!`. A constant rate and independent events (the
homogeneous Poisson process) are evidence, not proved.

## Tags

certificate, JSON, failure rate, MTBF, reliability demonstration, Poisson, confidence bound
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FailureRateBoundLit where
  /-- Must be `"failure-rate-bound"`. -/
  kind : String
  /-- The exposure `T` (> 0): operating time, distance or demands; the rate is per its unit. -/
  exposure : RatLit
  /-- Number of failures observed `k`. -/
  failures : Nat
  /-- The claimed bound `λᵤ` on the failure rate (≥ 0), per unit of exposure. -/
  bound : RatLit
  /-- The risk `α`, between 0 and 1: the confidence level is `1 − α`. -/
  risk : RatLit
  deriving FromJson, ToJson, Repr

/-- The data of a verified certificate. -/
structure FailureRateBoundData where
  /-- The exposure `T`. -/
  exposure : Rat
  /-- Number of failures. -/
  failures : Nat
  /-- The bound `λᵤ`. -/
  bound : Rat
  /-- The risk `α`. -/
  risk : Rat

/-- A verified `failure-rate-bound` certificate. -/
structure VerifiedFailureRateBound where
  /-- The data. -/
  data : FailureRateBoundData
  /-- **Proof**: `T > 0` and `λᵤ ≥ 0`. -/
  pos : 0 < data.exposure ∧ 0 ≤ data.bound
  /-- **Proof**: the certified bound on `P(N ≤ k)` at the mean `λᵤ T` is at most `α`. -/
  tail : Statistics.poissonCdfHi (data.bound * data.exposure) data.failures ≤ data.risk

/-- Validate a raw `failure-rate-bound` certificate. -/
def verifyFailureRateBound (c : FailureRateBoundLit) : Except String VerifiedFailureRateBound := do
  unless c.kind = "failure-rate-bound" do
    throw s!"kind: expected \"failure-rate-bound\", got \"{c.kind}\""
  checkVector "exposure, bound, risk" #[c.exposure, c.bound, c.risk] 3
  let d : FailureRateBoundData := ⟨c.exposure.toRat, c.failures, c.bound.toRat, c.risk.toRat⟩
  unless decide (0 < d.risk ∧ d.risk < 1) do
    throw s!"risk: {showShort d.risk} must be between 0 and 1 (the confidence level is 1 − risk)"
  if hp : 0 < d.exposure ∧ 0 ≤ d.bound then
    let P := Statistics.poissonCdfHi (d.bound * d.exposure) d.failures
    if ht : P ≤ d.risk then pure ⟨d, hp, ht⟩
    else
      throw s!"with a failure rate of {showShort d.bound}, at most {d.failures} failures in an \
        exposure of {showShort d.exposure} has probability up to {showShort P}, above the risk \
        {showShort d.risk}: the observation does not show that the rate is at most \
        {showShort d.bound} (a larger bound, or a longer exposure, may)"
  else throw "exposure: must be > 0, and the bound ≥ 0"

/-- `verifyFailureRateBound` of a certificate's JSON value. -/
def verifyFailureRateBoundOfJson (j : Json) : Except String VerifiedFailureRateBound := do
  let c ← fromJson? (α := FailureRateBoundLit) j
  verifyFailureRateBound c

/-- Parse a JSON string and `verifyFailureRateBound` it. -/
def verifyFailureRateBoundJson (s : String) : Except String VerifiedFailureRateBound := do
  let j ← Json.parse s
  verifyFailureRateBoundOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreStatisticsPoisson

open Englib.Run Englib.Cert

/-- Checks `failure-rate-bound` certificates. -/
def checkFailureRateBound : KindCheck := .json fun j => do
  let V ← verifyFailureRateBoundOfJson j
  let d := V.data
  pure ("bounded",
    s!"  (failure rate at most {showShort d.bound} per unit of exposure, at confidence \
      {showShort (1 - d.risk)}: {d.failures} failures in {showShort d.exposure} has \
      probability at most {showShort d.risk} for every larger rate; ",
    ["a constant failure rate over the exposure, failures independent of each other (the \
       homogeneous Poisson process), in the conditions of use",
      "the whole exposure counted, and every failure in it"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "failure-rate-bound", check := checkFailureRateBound }]

end Englib.Cert.Kinds.CoreStatisticsPoisson
