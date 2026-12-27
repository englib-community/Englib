/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.Detection.Defs

/-!
# Detection limit certificates (JSON)

A `detection-limit` certificate claims that a sensor or an assay detects a concentration: with a
linear calibration (slope `m`) and a blank of standard deviation `σ`, a signal counts as detected
above `blank + k σ`, which is reached exactly from the limit `k σ / m` on
(`Englib.EnvironmentalBiotech.Detection`).

```json
{ "kind": "detection-limit", "blank": {...}, "slope": {...}, "sigma": {...}, "factor": {...},
  "concentration": {...} }
```

Units: the signal's unit for the blank and `σ`; signal per concentration for the slope;
concentration for the limit and the claim. The factor `k` (often 3) comes from the method that
applies, which the certificate carries.

## Main definitions

* `Cert.DetectionLit`, `Cert.VerifiedDetection`, `Cert.verifyDetectionJson`.

## Main statements

* `Cert.VerifiedDetection.detected` (in `Englib.Cert.EnvironmentalBiotech.Detection.Meaning`): **the
  concentration is detected**, and so is every higher
  one.

## Tags

certificate, JSON, limit of detection, biosensor, assay
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DetectionLit where
  /-- Must be `"detection-limit"`. -/
  kind : String
  /-- Mean signal of the blank. -/
  blank : RatLit
  /-- Slope of the calibration. -/
  slope : RatLit
  /-- Standard deviation of the blank. -/
  sigma : RatLit
  /-- Factor `k` of the method. -/
  factor : RatLit
  /-- Concentration claimed detected. -/
  concentration : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive slope and the signal at the concentration at least `blank + k σ`. -/
def DetectionCheck (b m s kf x : Rat) : Prop :=
  0 < m ∧ b + kf * s ≤ Detection.signalQ b m x

instance (b m s kf x : Rat) : Decidable (DetectionCheck b m s kf x) := by
  unfold DetectionCheck; infer_instance

/-- A verified `detection-limit` certificate. -/
structure VerifiedDetection where
  /-- Mean signal of the blank. -/
  b : Rat
  /-- Slope of the calibration. -/
  m : Rat
  /-- Standard deviation of the blank. -/
  s : Rat
  /-- Factor `k` of the method. -/
  kf : Rat
  /-- Concentration claimed detected. -/
  x : Rat
  /-- **Proof** of the check. -/
  ok : DetectionCheck b m s kf x
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("sigma", s), ("factor", kf)]

/-- Validate a raw `detection-limit` certificate. -/
def verifyDetection (c : DetectionLit) : Except String VerifiedDetection := do
  unless c.kind = "detection-limit" do
    throw s!"kind: expected \"detection-limit\", got \"{c.kind}\""
  checkVector "data" #[c.blank, c.slope, c.sigma, c.factor, c.concentration] 5
  let b := c.blank.toRat
  let m := c.slope.toRat
  let s := c.sigma.toRat
  let kf := c.factor.toRat
  let x := c.concentration.toRat
  let hs ← possible? [("sigma", s), ("factor", kf)]
  if h : DetectionCheck b m s kf x then
    pure ⟨b, m, s, kf, x, h, hs.down⟩
  else
    unless decide (0 < m) do throw "slope: must be positive"
    throw s!"detection: the limit is {showShort (Detection.limitQ kf s m)}, above the \
      {showShort x} claimed detected. A steeper calibration or a quieter blank lowers it"

/-- `verifyDetection` of a certificate's JSON value. -/
def verifyDetectionOfJson (j : Json) : Except String VerifiedDetection := do
  let c ← fromJson? (α := DetectionLit) j
  verifyDetection c

/-- Parse a JSON string and `verifyDetection` it. -/
def verifyDetectionJson (s : String) : Except String VerifiedDetection := do
  let j ← Json.parse s
  verifyDetectionOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechDetection

open Englib.Run Englib.Cert

/-- Checks `detection-limit` certificates. -/
def checkDetection : KindCheck := .json fun j => do
  let V ← verifyDetectionOfJson j
  pure ("detected",
    s!"  (limit {showShort (Detection.limitQ V.kf V.s V.m)}; ",
    ["a linear calibration at low concentrations",
      "the factor k of the method that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "detection-limit", check := checkDetection }]

end Englib.Cert.Kinds.EnvironmentalBiotechDetection
