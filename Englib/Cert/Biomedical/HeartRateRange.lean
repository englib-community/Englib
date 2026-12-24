/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.HeartRate.Defs

/-!
# Heart rate range certificates (JSON)

A `heart-rate-range` certificate claims that every beat of a recording has a rate inside a range
(`Englib.Biomedical.HeartRate`): an interval of `RR` seconds between two beats is a rate of
`60 / RR` beats per minute. This is not medical advice: the range comes from whoever asks.

```json
{ "kind": "heart-rate-range", "intervals": [{...}, ...], "minRate": {...}, "maxRate": {...} }
```

Units: s for the intervals, beats per minute for the rates.

## Main definitions

* `Cert.HeartRateRangeLit`, `Cert.VerifiedHeartRateRange`, `Cert.verifyHeartRateRangeJson`.

## Main statements

* `Cert.VerifiedHeartRateRange.within` (in `Englib.Cert.Biomedical.HeartRateRange.Meaning`): **every
  beat has a rate inside the range**, and so does any
  interval between two of the recorded ones.

## Tags

certificate, JSON, heart rate, RR interval, ECG
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure HeartRateRangeLit where
  /-- Must be `"heart-rate-range"`. -/
  kind : String
  /-- Intervals between beats (s). -/
  intervals : Array RatLit
  /-- Lowest rate of the range (beats per minute). -/
  minRate : RatLit
  /-- Highest rate of the range (beats per minute). -/
  maxRate : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: every interval positive and its rate inside `[lo, hi]`. -/
def HeartRateRangeCheck {n : Nat} (rr : Fin n → Rat) (lo hi : Rat) : Prop :=
  ∀ i, 0 < rr i ∧ lo ≤ HeartRate.rateQ (rr i) ∧ HeartRate.rateQ (rr i) ≤ hi

instance {n : Nat} (rr : Fin n → Rat) (lo hi : Rat) : Decidable (HeartRateRangeCheck rr lo hi) := by
  unfold HeartRateRangeCheck; infer_instance

/-- A verified `heart-rate-range` certificate. -/
structure VerifiedHeartRateRange where
  /-- Number of intervals. -/
  n : Nat
  /-- Intervals between beats (s). -/
  rr : Fin n → Rat
  /-- Lowest rate of the range. -/
  lo : Rat
  /-- Highest rate of the range. -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : HeartRateRangeCheck rr lo hi

/-- Validate a raw `heart-rate-range` certificate. -/
def verifyHeartRateRange (c : HeartRateRangeLit) : Except String VerifiedHeartRateRange := do
  unless c.kind = "heart-rate-range" do
    throw s!"kind: expected \"heart-rate-range\", got \"{c.kind}\""
  let n := c.intervals.size
  if n = 0 then throw "intervals: no interval given"
  checkVector "intervals" c.intervals n
  checkVector "range" #[c.minRate, c.maxRate] 2
  let rr : Fin n → Rat := fun i => vecEntry c.intervals i
  let lo := c.minRate.toRat
  let hi := c.maxRate.toRat
  if h : HeartRateRangeCheck rr lo hi then pure ⟨n, rr, lo, hi, h⟩
  else
    let xs := c.intervals.toList.map RatLit.toRat
    match (List.range xs.length).find? (fun i => !(0 < xs.getD i 0)) with
    | some i => throw s!"intervals: interval {i + 1} must be positive"
    | none =>
      let bad := (List.range xs.length).find? (fun i =>
        !(lo ≤ HeartRate.rateQ (xs.getD i 0) ∧ HeartRate.rateQ (xs.getD i 0) ≤ hi))
      let i := bad.getD 0
      let r := HeartRate.rateQ (xs.getD i 0)
      throw s!"rate: beat {i + 1} ({showShort (xs.getD i 0)} s) is \
        {showShort r} per minute, outside {showShort lo} to {showShort hi}"

/-- `verifyHeartRateRange` of a certificate's JSON value. -/
def verifyHeartRateRangeOfJson (j : Json) : Except String VerifiedHeartRateRange := do
  let c ← fromJson? (α := HeartRateRangeLit) j
  verifyHeartRateRange c

/-- Parse a JSON string and `verifyHeartRateRange` it. -/
def verifyHeartRateRangeJson (s : String) : Except String VerifiedHeartRateRange := do
  let j ← Json.parse s
  verifyHeartRateRangeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalHeartRateRange

open Englib.Run Englib.Cert

/-- Checks `heart-rate-range` certificates. -/
def checkHeartRateRange : KindCheck := .json fun j => do
  let V ← verifyHeartRateRangeOfJson j
  pure ("in-range",
    s!"  ({V.n} beats between {showShort V.lo} and {showShort V.hi} per minute; ",
    ["intervals measured between detected beats: missed or extra beats change them",
      "not medical advice: the range comes from whoever asks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "heart-rate-range", check := checkHeartRateRange }]

end Englib.Cert.Kinds.BiomedicalHeartRateRange
