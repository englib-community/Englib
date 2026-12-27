/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Irrigation.Defs

/-!
# Irrigation certificates (JSON)

An `irrigation` certificate claims that the water applied to a field, after losses, plus the
effective rain covers the water used by the crop over a period.

```json
{ "kind": "irrigation", "kc": {}, "et0": {}, "rain": {}, "efficiency": {}, "applied": {} }
```

Units: no unit, mm, mm, no unit (0 to 1), mm. `kc` is the crop coefficient and `et0` the reference
evapotranspiration of the period (from the method the user follows).

## Main definitions

* `Cert.IrrigationLit`, `Cert.VerifiedIrrigation`, `Cert.verifyIrrigationJson`.

## Main statements

* `Cert.VerifiedIrrigation.covers`: **the water reaching the crop plus the rain covers its need**.
* `Cert.VerifiedIrrigation.enough` (in `Englib.Cert.OtherEngineering.Irrigation.Meaning`): the water
  applied is at least the gross need.

## Tags

certificate, JSON, irrigation, crop water need
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure IrrigationLit where
  /-- Must be `"irrigation"`. -/
  kind : String
  /-- Crop coefficient. -/
  kc : RatLit
  /-- Reference evapotranspiration (mm). -/
  et0 : RatLit
  /-- Effective rain (mm). -/
  rain : RatLit
  /-- Efficiency of the irrigation (0 to 1). -/
  efficiency : RatLit
  /-- Water applied (mm). -/
  applied : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified irrigation certificate. -/
structure VerifiedIrrigation where
  /-- Crop coefficient. -/
  Kc : Rat
  /-- Reference evapotranspiration. -/
  ET₀ : Rat
  /-- Rain. -/
  Pe : Rat
  /-- Efficiency. -/
  e : Rat
  /-- Water applied. -/
  W : Rat
  /-- **Proof** of the check. -/
  ok : 0 < e ∧ e ≤ 1 ∧ 0 ≤ W ∧ Kc * ET₀ ≤ e * W + Pe
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("kc", Kc), ("et0", ET₀), ("rain", Pe)]

/-- **The water reaching the crop plus the rain covers its need.** -/
theorem VerifiedIrrigation.covers (V : VerifiedIrrigation) : V.Kc * V.ET₀ ≤ V.e * V.W + V.Pe :=
  V.ok.2.2.2

/-- Validate a raw `irrigation` certificate. -/
def verifyIrrigation (c : IrrigationLit) : Except String VerifiedIrrigation := do
  unless c.kind = "irrigation" do throw s!"kind: expected \"irrigation\", got \"{c.kind}\""
  checkVector "data" #[c.kc, c.et0, c.rain, c.efficiency, c.applied] 5
  let Kc := c.kc.toRat
  let ET₀ := c.et0.toRat
  let Pe := c.rain.toRat
  let e := c.efficiency.toRat
  let W := c.applied.toRat
  let hs ← possible? [("kc", Kc), ("et0", ET₀), ("rain", Pe)]
  if h : 0 < e ∧ e ≤ 1 ∧ 0 ≤ W ∧ Kc * ET₀ ≤ e * W + Pe then pure ⟨Kc, ET₀, Pe, e, W, h, hs.down⟩
  else
    unless decide (0 < e ∧ e ≤ 1) do throw "efficiency: must be above 0 and at most 1"
    unless decide (0 ≤ W) do throw "applied: must not be negative"
    throw s!"the crop needs {showDec (Kc * ET₀) 1} mm; the rain and the water that reaches it give \
      {showDec (e * W + Pe) 1} mm; apply at least \
      {showDecUp (Irrigation.grossQ Kc ET₀ Pe e) 1} mm"

/-- `verifyIrrigation` of a certificate's JSON value. -/
def verifyIrrigationOfJson (j : Json) : Except String VerifiedIrrigation := do
  let c ← fromJson? (α := IrrigationLit) j
  verifyIrrigation c

/-- Parse a JSON string and `verifyIrrigation` it. -/
def verifyIrrigationJson (s : String) : Except String VerifiedIrrigation := do
  let j ← Json.parse s
  verifyIrrigationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringIrrigation

open Englib.Run Englib.Cert

/-- Checks `irrigation` certificates. -/
def checkIrrigation : KindCheck := .json fun j => do
  let V ← verifyIrrigationOfJson j
  pure ("need-covered",
    s!"  ({V.W} mm applied; ",
    ["reference evapotranspiration", "crop coefficient", "effective rain"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "irrigation", check := checkIrrigation }]

end Englib.Cert.Kinds.OtherEngineeringIrrigation
