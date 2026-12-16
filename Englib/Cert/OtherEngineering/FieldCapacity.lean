/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.FieldCapacity

/-!
# Field capacity certificates (JSON)

A `field-capacity` certificate claims that a farm machine covers at least an area per hour, and so
at any higher speed (`Englib.OtherEngineering.FieldCapacity`): `w v e`.

```json
{ "kind": "field-capacity", "width": {...}, "speed": {...}, "efficiency": {...}, "minRate": {...}
  }
```

Units: m, m/h, m²/h.

## Main definitions

* `Cert.FieldCapacityLit`, `Cert.VerifiedFieldCapacity`, `Cert.verifyFieldCapacityJson`.

## Main statements

* `Cert.VerifiedFieldCapacity.covers`: **the machine covers at least the area claimed**.

## Tags

certificate, JSON, field capacity, farm machinery, agricultural engineering
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FieldCapacityLit where
  /-- Must be `"field-capacity"`. -/
  kind : String
  /-- Working width (m). -/
  width : RatLit
  /-- Speed (m/h). -/
  speed : RatLit
  /-- Field efficiency. -/
  efficiency : RatLit
  /-- Smallest area rate claimed (m²/h). -/
  minRate : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: width and efficiency not negative, rate at least the claim. -/
def FieldCapacityCheck (w v e a : ℚ) : Prop :=
  0 ≤ w ∧ 0 ≤ e ∧ a ≤ FieldCapacity.rate w v e

instance (w v e a : ℚ) : Decidable (FieldCapacityCheck w v e a) := by
  unfold FieldCapacityCheck; infer_instance

/-- A verified `field-capacity` certificate. -/
structure VerifiedFieldCapacity where
  /-- Working width (m). -/
  w : ℚ
  /-- Speed (m/h). -/
  v : ℚ
  /-- Field efficiency. -/
  e : ℚ
  /-- Smallest area rate claimed (m²/h). -/
  a : ℚ
  /-- **Proof** of the check. -/
  ok : FieldCapacityCheck w v e a

/-- **The machine covers at least the area claimed**, and so faster. -/
theorem VerifiedFieldCapacity.covers (V : VerifiedFieldCapacity) {v' : ℚ} (h : V.v ≤ v') :
    V.a ≤ FieldCapacity.rate V.w v' V.e :=
  V.ok.2.2.trans (FieldCapacity.rate_mono V.ok.1 V.ok.2.1 h)

/-- Validate a raw `field-capacity` certificate. -/
def verifyFieldCapacity (cert : FieldCapacityLit) : Except String VerifiedFieldCapacity := do
  unless cert.kind = "field-capacity" do
    throw s!"kind: expected \"field-capacity\", got \"{cert.kind}\""
  checkVector "data" #[cert.width, cert.speed, cert.efficiency, cert.minRate] 4
  let w := cert.width.toRat
  let v := cert.speed.toRat
  let e := cert.efficiency.toRat
  let a := cert.minRate.toRat
  if hok : FieldCapacityCheck w v e a then
    pure ⟨w, v, e, a, hok⟩
  else
    unless decide (0 ≤ w ∧ 0 ≤ e) do throw "width, efficiency: must not be negative"
    throw s!"rate: {showShort (FieldCapacity.rate w v e)} m²/h, less than the {showShort a} claimed"

/-- Parse a JSON string and `verifyFieldCapacity` it. -/
def verifyFieldCapacityJson (s : String) : Except String VerifiedFieldCapacity := do
  let j ← Json.parse s
  let cert ← fromJson? (α := FieldCapacityLit) j
  verifyFieldCapacity cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringFieldCapacity

open Englib.Run Englib.Cert

/-- Checks `field-capacity` certificates. -/
def checkFieldCapacity : KindCheck := .simple fun contents => do
  let V ← verifyFieldCapacityJson contents
  pure ("covers",
    s!"  ({showShort (FieldCapacity.rate V.w V.v V.e)} m²/h; ",
    ["the field efficiency measured or taken from the method used for this machine and field",
      "the speed the soil and the operation allow"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "field-capacity", check := checkFieldCapacity }]

end Englib.Cert.Kinds.OtherEngineeringFieldCapacity
