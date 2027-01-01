/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Statistics.Hoeffding.Defs

/-!
# Sample mean bound certificates (JSON)

A `sample-mean-bound` certificate: independent samples of a quantity that always lies between
`low` and `high`, a bound on its true mean, the `side` of that bound and a risk `α`. The claim:
the mean is at most the bound (`"upper"`), or at least the bound (`"lower"`), with confidence
`1 − α` (Hoeffding's inequality).

```json
{ "kind": "sample-mean-bound", "low": 0, "high": 1, "side": "upper", "bound": 0.75, "risk": 0.05,
  "samples": [0.25, 0.75, 0.5, 0.25] }
```

## Main definitions

* `Cert.SampleMeanBoundLit`, `Cert.VerifiedSampleMeanBound`, `Cert.verifySampleMeanBoundJson`.

## Main statements

In `Englib.Cert.Core.Statistics.Hoeffding.Meaning`:

* `Cert.VerifiedSampleMeanBound.rejects`: **if the true mean were beyond the bound, samples with
  an average as favourable as the recorded one would have probability at most `α`**.

## Implementation notes

One pass over the samples and a few terms of the exponential series. A lower bound is checked as
an upper bound on the negated samples. The independence of the samples and the limits of the
quantity are evidence, not proved.

## Tags

certificate, JSON, Monte Carlo, confidence bound, Hoeffding
-/

@[expose] public section

open Englib.Run Englib.Statistics

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SampleMeanBoundLit where
  /-- Must be `"sample-mean-bound"`. -/
  kind : String
  /-- No sample, and no possible value of the quantity, is below this. -/
  low : RatLit
  /-- No sample, and no possible value of the quantity, is above this. -/
  high : RatLit
  /-- `"upper"`: the mean is at most `bound`; `"lower"`: at least `bound`. -/
  side : String
  /-- The claimed bound on the true mean. -/
  bound : RatLit
  /-- The risk `α`, between 0 and 1: the confidence level is `1 − α`. -/
  risk : RatLit
  /-- The independent samples. -/
  samples : Array RatLit
  deriving FromJson, ToJson, Repr

/-- The data of a verified certificate. -/
structure SampleMeanBoundData where
  /-- Least possible value. -/
  low : Rat
  /-- Greatest possible value. -/
  high : Rat
  /-- Whether the bound is an upper bound. -/
  upper : Bool
  /-- The claimed bound. -/
  bound : Rat
  /-- The risk `α`. -/
  risk : Rat
  /-- The samples. -/
  samples : List Rat

/-- `v` for an upper bound, `−v` for a lower bound. -/
def SampleMeanBoundData.mirror (d : SampleMeanBoundData) (v : Rat) : Rat :=
  if d.upper then v else -v

/-- The check: `Hoeffding.shows` on the data, or on the negated data for a lower bound. -/
def SampleMeanBoundData.shows (d : SampleMeanBoundData) : Bool :=
  Hoeffding.shows (if d.upper then d.low else -d.high) (if d.upper then d.high else -d.low)
    (d.mirror d.bound) d.risk (d.samples.map d.mirror)

/-- A verified `sample-mean-bound` certificate. -/
structure VerifiedSampleMeanBound where
  /-- The data. -/
  data : SampleMeanBoundData
  /-- **Proof**: the samples show the bound. -/
  valid : data.shows = true

/-- Why the samples of `d` do not show its bound. -/
def SampleMeanBoundData.reason (d : SampleMeanBoundData) : String :=
  let a := if d.upper then d.low else -d.high
  let b := if d.upper then d.high else -d.low
  let m := d.mirror d.bound
  let mean := Hoeffding.meanUp a b (d.samples.map d.mirror)
  let sideWord := if d.upper then "below" else "above"
  if m ≤ mean then
    s!"the average of the samples, {showShort (d.mirror mean)}, is not {sideWord} the bound \
      {showShort d.bound}"
  else
    let x := Hoeffding.exponent d.samples.length a b (m - mean)
    s!"{d.samples.length} samples with average {showShort (d.mirror mean)} do not show that the \
      mean is {if d.upper then "at most" else "at least"} {showShort d.bound} at risk \
      {showShort d.risk}: 2n(t/(high - low))^2 is {showShort x}, and it must be at least \
      ln(1/risk) (a bound further from the average, or more samples, may)"

/-- Validate a raw `sample-mean-bound` certificate. -/
def verifySampleMeanBound (c : SampleMeanBoundLit) : Except String VerifiedSampleMeanBound := do
  unless c.kind = "sample-mean-bound" do
    throw s!"kind: expected \"sample-mean-bound\", got \"{c.kind}\""
  checkVector "low, high, bound, risk" #[c.low, c.high, c.bound, c.risk] 4
  checkVector "samples" c.samples c.samples.size
  unless c.side = "upper" ∨ c.side = "lower" do
    throw s!"side: expected \"upper\" or \"lower\", got \"{c.side}\""
  let d : SampleMeanBoundData :=
    ⟨c.low.toRat, c.high.toRat, c.side == "upper", c.bound.toRat, c.risk.toRat,
      (c.samples.map RatLit.toRat).toList⟩
  unless decide (d.low < d.high) do throw "low: must be below high"
  unless decide (0 < d.risk ∧ d.risk < 1) do
    throw s!"risk: {showShort d.risk} must be between 0 and 1 (the confidence level is 1 − risk)"
  if d.samples.isEmpty then throw "samples: none given"
  if let some v := d.samples.find? (fun v => decide (v < d.low ∨ d.high < v)) then
    throw s!"samples: {showShort v} is outside [{showShort d.low}, {showShort d.high}]"
  if h : d.shows = true then pure ⟨d, h⟩
  else throw d.reason

/-- `verifySampleMeanBound` of a certificate's JSON value. -/
def verifySampleMeanBoundOfJson (j : Json) : Except String VerifiedSampleMeanBound := do
  let c ← fromJson? (α := SampleMeanBoundLit) j
  verifySampleMeanBound c

/-- Parse a JSON string and `verifySampleMeanBound` it. -/
def verifySampleMeanBoundJson (s : String) : Except String VerifiedSampleMeanBound := do
  let j ← Json.parse s
  verifySampleMeanBoundOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreStatisticsHoeffding

open Englib.Run Englib.Cert

/-- Checks `sample-mean-bound` certificates. -/
def checkSampleMeanBound : KindCheck := .json fun j => do
  let V ← verifySampleMeanBoundOfJson j
  let d := V.data
  pure ("mean-bounded",
    s!"  (mean {if d.upper then "at most" else "at least"} {showShort d.bound} at confidence \
      {showShort (1 - d.risk)}, from {d.samples.length} samples; ",
    ["the samples are independent, drawn from one distribution, and all of them are given (none \
       left out, and no restart until the result is favourable)",
      "the quantity can never be below low or above high"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sample-mean-bound", check := checkSampleMeanBound }]

end Englib.Cert.Kinds.CoreStatisticsHoeffding
