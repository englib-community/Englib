/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Calibration.Defs

/-!
# Two-point calibration certificates (JSON)

A `calibration-line` certificate claims that a sensor calibrated at two points `(r₁, y₁)` and `(r₂,
y₂)` reports values within a range for every raw reading in a span
(`Englib.OtherEngineering.Calibration`): the line through the two points keeps the order of the
readings.

```json
{ "kind": "calibration-line", "raw1": {...}, "value1": {...}, "raw2": {...}, "value2": {...},
  "rawLow": {...}, "rawHigh": {...}, "low": {...}, "high": {...} }
```

Units: the raw unit for the readings (counts, mV) and the measured unit for the values.

## Main definitions

* `Cert.CalibrationLineLit`, `Cert.VerifiedCalibrationLine`, `Cert.verifyCalibrationLineJson`.

## Main statements

* `Cert.VerifiedCalibrationLine.value_mem` (in
  `Englib.Cert.OtherEngineering.CalibrationLine.Meaning`): **every reading of the span gives a value
  in the
  range**.

## Tags

certificate, JSON, calibration, sensor, two-point
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CalibrationLineLit where
  /-- Must be `"calibration-line"`. -/
  kind : String
  /-- First calibration reading. -/
  raw1 : RatLit
  /-- First calibration value. -/
  value1 : RatLit
  /-- Second calibration reading. -/
  raw2 : RatLit
  /-- Second calibration value. -/
  value2 : RatLit
  /-- Lowest raw reading of the span. -/
  rawLow : RatLit
  /-- Highest raw reading of the span. -/
  rawHigh : RatLit
  /-- Lowest value claimed. -/
  low : RatLit
  /-- Highest value claimed. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `r₁ < r₂`, `y₁ ≤ y₂`, `ra ≤ rb`, and the values at the ends of the span in
`[lo, hi]`. -/
def CalibrationLineCheck (r1 y1 r2 y2 ra rb lo hi : Rat) : Prop :=
  r1 < r2 ∧ y1 ≤ y2 ∧ ra ≤ rb ∧ lo ≤ Calibration.valueQ r1 y1 r2 y2 ra ∧
    Calibration.valueQ r1 y1 r2 y2 rb ≤ hi

instance (r1 y1 r2 y2 ra rb lo hi : Rat) :
    Decidable (CalibrationLineCheck r1 y1 r2 y2 ra rb lo hi) := by
  unfold CalibrationLineCheck; infer_instance

/-- A verified `calibration-line` certificate. -/
structure VerifiedCalibrationLine where
  /-- First calibration reading. -/
  r1 : Rat
  /-- First calibration value. -/
  y1 : Rat
  /-- Second calibration reading. -/
  r2 : Rat
  /-- Second calibration value. -/
  y2 : Rat
  /-- Lowest raw reading of the span. -/
  ra : Rat
  /-- Highest raw reading of the span. -/
  rb : Rat
  /-- Lowest value claimed. -/
  lo : Rat
  /-- Highest value claimed. -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : CalibrationLineCheck r1 y1 r2 y2 ra rb lo hi

/-- Validate a raw `calibration-line` certificate. -/
def verifyCalibrationLine (cert : CalibrationLineLit) : Except String VerifiedCalibrationLine := do
  unless cert.kind = "calibration-line" do
    throw s!"kind: expected \"calibration-line\", got \"{cert.kind}\""
  checkVector "data" #[cert.raw1, cert.value1, cert.raw2, cert.value2, cert.rawLow, cert.rawHigh,
    cert.low, cert.high] 8
  let r1 := cert.raw1.toRat
  let y1 := cert.value1.toRat
  let r2 := cert.raw2.toRat
  let y2 := cert.value2.toRat
  let ra := cert.rawLow.toRat
  let rb := cert.rawHigh.toRat
  let lo := cert.low.toRat
  let hi := cert.high.toRat
  if hok : CalibrationLineCheck r1 y1 r2 y2 ra rb lo hi then
    pure ⟨r1, y1, r2, y2, ra, rb, lo, hi, hok⟩
  else
    unless decide (r1 < r2) do throw "raw2: must be above raw1"
    unless decide (y1 ≤ y2) do throw "value2: must not be below value1"
    unless decide (ra ≤ rb) do throw "rawHigh: must not be below rawLow"
    throw s!"values: {showShort (Calibration.valueQ r1 y1 r2 y2 ra)} to \
      {showShort (Calibration.valueQ r1 y1 r2 y2 rb)} over the span, outside {showShort lo} to \
      {showShort hi}"

/-- `verifyCalibrationLine` of a certificate's JSON value. -/
def verifyCalibrationLineOfJson (j : Json) : Except String VerifiedCalibrationLine := do
  let cert ← fromJson? (α := CalibrationLineLit) j
  verifyCalibrationLine cert

/-- Parse a JSON string and `verifyCalibrationLine` it. -/
def verifyCalibrationLineJson (s : String) : Except String VerifiedCalibrationLine := do
  let j ← Json.parse s
  verifyCalibrationLineOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringCalibrationLine

open Englib.Run Englib.Cert

/-- Checks `calibration-line` certificates. -/
def checkCalibrationLine : KindCheck := .json fun j => do
  let V ← verifyCalibrationLineOfJson j
  pure ("in-range",
    s!"  ({showShort (Calibration.valueQ V.r1 V.y1 V.r2 V.y2 V.ra)} to " ++
      s!"{showShort (Calibration.valueQ V.r1 V.y1 V.r2 V.y2 V.rb)}; ",
    ["a linear sensor between and around the two points",
      "the calibration standards' own uncertainty is another check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "calibration-line", check := checkCalibrationLine }]

end Englib.Cert.Kinds.OtherEngineeringCalibrationLine
