/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.Rollover

/-!
# Static rollover threshold certificates (JSON)

A `rollover-threshold` certificate claims that a rigid vehicle does not lift its inner wheels below
a lateral acceleration (`Englib.Automotive.Rollover`): the threshold is `g t / (2 h)`, and up to it
the weight's moment holds the vehicle.

```json
{ "kind": "rollover-threshold", "gravity": {...}, "track": {...}, "height": {...}, "minThreshold":
  {...} }
```

Units: m/s², m.

## Main definitions

* `Cert.RolloverThresholdLit`, `Cert.VerifiedRolloverThreshold`, `Cert.verifyRolloverThresholdJson`.

## Main statements

* `Cert.VerifiedRolloverThreshold.no_lift`: **up to the lateral acceleration claimed the inner
  wheels stay down**.

## Tags

certificate, JSON, rollover, static stability factor, vehicle safety
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RolloverThresholdLit where
  /-- Must be `"rollover-threshold"`. -/
  kind : String
  /-- Acceleration of gravity (m/s²). -/
  gravity : RatLit
  /-- Track width (m). -/
  track : RatLit
  /-- Height of the centre of mass (m). -/
  height : RatLit
  /-- Smallest threshold claimed (m/s²). -/
  minThreshold : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive height and the threshold at least the claim. -/
def RolloverThresholdCheck (g t h a : ℚ) : Prop :=
  0 < h ∧ a ≤ Rollover.threshold g t h

instance (g t h a : ℚ) : Decidable (RolloverThresholdCheck g t h a) := by
  unfold RolloverThresholdCheck; infer_instance

/-- A verified `rollover-threshold` certificate. -/
structure VerifiedRolloverThreshold where
  /-- Acceleration of gravity (m/s²). -/
  g : ℚ
  /-- Track width (m). -/
  t : ℚ
  /-- Height of the centre of mass (m). -/
  h : ℚ
  /-- Smallest threshold claimed (m/s²). -/
  a : ℚ
  /-- **Proof** of the check. -/
  ok : RolloverThresholdCheck g t h a

/-- **Up to the lateral acceleration claimed the inner wheels stay down.** -/
theorem VerifiedRolloverThreshold.no_lift (V : VerifiedRolloverThreshold) {x : ℚ} (hx : x ≤ V.a) :
    x * V.h ≤ V.g * V.t / 2 :=
  Rollover.no_lift V.ok.1 (hx.trans V.ok.2)

/-- Validate a raw `rollover-threshold` certificate. -/
def verifyRolloverThreshold (cert : RolloverThresholdLit) :
    Except String VerifiedRolloverThreshold := do
  unless cert.kind = "rollover-threshold" do
    throw s!"kind: expected \"rollover-threshold\", got \"{cert.kind}\""
  checkVector "data" #[cert.gravity, cert.track, cert.height, cert.minThreshold] 4
  let g := cert.gravity.toRat
  let t := cert.track.toRat
  let h := cert.height.toRat
  let a := cert.minThreshold.toRat
  if hok : RolloverThresholdCheck g t h a then
    pure ⟨g, t, h, a, hok⟩
  else
    unless decide (0 < h) do throw "height: must be positive"
    throw s!"threshold: {showShort (Rollover.threshold g t h)} m/s², less than the {showShort a} \
      claimed. A wider track or a lower centre of mass raises it"

/-- Parse a JSON string and `verifyRolloverThreshold` it. -/
def verifyRolloverThresholdJson (s : String) : Except String VerifiedRolloverThreshold := do
  let j ← Json.parse s
  let cert ← fromJson? (α := RolloverThresholdLit) j
  verifyRolloverThreshold cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveRollover

open Englib.Run Englib.Cert

/-- Checks `rollover-threshold` certificates. -/
def checkRolloverThreshold : KindCheck := .simple fun contents => do
  let V ← verifyRolloverThresholdJson contents
  pure ("stays-down",
    s!"  (threshold {showShort (Rollover.threshold V.g V.t V.h)} m/s²; ",
    ["a rigid body on a flat road: suspension roll and tyre deflection lower the real threshold",
      "tripped rollovers on kerbs or soft ground are not covered"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "rollover-threshold", check := checkRolloverThreshold }]

end Englib.Cert.Kinds.AutomotiveRollover
