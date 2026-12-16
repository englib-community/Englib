/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Calibration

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

* `Cert.VerifiedCalibrationLine.value_mem`: **every reading of the span gives a value in the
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
def CalibrationLineCheck (r1 y1 r2 y2 ra rb lo hi : ℚ) : Prop :=
  r1 < r2 ∧ y1 ≤ y2 ∧ ra ≤ rb ∧ lo ≤ Calibration.value r1 y1 r2 y2 ra ∧
    Calibration.value r1 y1 r2 y2 rb ≤ hi

instance (r1 y1 r2 y2 ra rb lo hi : ℚ) :
    Decidable (CalibrationLineCheck r1 y1 r2 y2 ra rb lo hi) := by
  unfold CalibrationLineCheck; infer_instance

/-- A verified `calibration-line` certificate. -/
structure VerifiedCalibrationLine where
  /-- First calibration reading. -/
  r1 : ℚ
  /-- First calibration value. -/
  y1 : ℚ
  /-- Second calibration reading. -/
  r2 : ℚ
  /-- Second calibration value. -/
  y2 : ℚ
  /-- Lowest raw reading of the span. -/
  ra : ℚ
  /-- Highest raw reading of the span. -/
  rb : ℚ
  /-- Lowest value claimed. -/
  lo : ℚ
  /-- Highest value claimed. -/
  hi : ℚ
  /-- **Proof** of the check. -/
  ok : CalibrationLineCheck r1 y1 r2 y2 ra rb lo hi

/-- **Every reading of the span gives a value in the range.** -/
theorem VerifiedCalibrationLine.value_mem (V : VerifiedCalibrationLine) {r : ℚ} (h1 : V.ra ≤ r)
    (h2 : r ≤ V.rb) :
    V.lo ≤ Calibration.value V.r1 V.y1 V.r2 V.y2 r ∧
      Calibration.value V.r1 V.y1 V.r2 V.y2 r ≤ V.hi := by
  obtain ⟨hr, hy, -, hlo, hhi⟩ := V.ok
  exact ⟨hlo.trans (Calibration.mono hr hy h1), (Calibration.mono hr hy h2).trans hhi⟩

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
    throw s!"values: {showShort (Calibration.value r1 y1 r2 y2 ra)} to \
      {showShort (Calibration.value r1 y1 r2 y2 rb)} over the span, outside {showShort lo} to \
      {showShort hi}"

/-- Parse a JSON string and `verifyCalibrationLine` it. -/
def verifyCalibrationLineJson (s : String) : Except String VerifiedCalibrationLine := do
  let j ← Json.parse s
  let cert ← fromJson? (α := CalibrationLineLit) j
  verifyCalibrationLine cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringCalibrationLine

open Englib.Run Englib.Cert

/-- Checks `calibration-line` certificates. -/
def checkCalibrationLine : KindCheck := .simple fun contents => do
  let V ← verifyCalibrationLineJson contents
  pure ("in-range",
    s!"  ({showShort (Calibration.value V.r1 V.y1 V.r2 V.y2 V.ra)} to " ++
      s!"{showShort (Calibration.value V.r1 V.y1 V.r2 V.y2 V.rb)}; ",
    ["a linear sensor between and around the two points",
      "the calibration standards' own uncertainty is another check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "calibration-line", check := checkCalibrationLine }]

end Englib.Cert.Kinds.OtherEngineeringCalibrationLine
