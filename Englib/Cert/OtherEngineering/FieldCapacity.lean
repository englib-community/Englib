/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.FieldCapacity.Defs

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

* `Cert.VerifiedFieldCapacity.covers` (in `Englib.Cert.OtherEngineering.FieldCapacity.Meaning`):
  **the machine covers at least the area claimed**.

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
def FieldCapacityCheck (w v e a : Rat) : Prop :=
  0 ≤ w ∧ 0 ≤ e ∧ a ≤ FieldCapacity.rateQ w v e

instance (w v e a : Rat) : Decidable (FieldCapacityCheck w v e a) := by
  unfold FieldCapacityCheck; infer_instance

/-- A verified `field-capacity` certificate. -/
structure VerifiedFieldCapacity where
  /-- Working width (m). -/
  w : Rat
  /-- Speed (m/h). -/
  v : Rat
  /-- Field efficiency. -/
  e : Rat
  /-- Smallest area rate claimed (m²/h). -/
  a : Rat
  /-- **Proof** of the check. -/
  ok : FieldCapacityCheck w v e a
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("efficiency", e)]

/-- Validate a raw `field-capacity` certificate. -/
def verifyFieldCapacity (cert : FieldCapacityLit) : Except String VerifiedFieldCapacity := do
  unless cert.kind = "field-capacity" do
    throw s!"kind: expected \"field-capacity\", got \"{cert.kind}\""
  checkVector "data" #[cert.width, cert.speed, cert.efficiency, cert.minRate] 4
  let w := cert.width.toRat
  let v := cert.speed.toRat
  let e := cert.efficiency.toRat
  let a := cert.minRate.toRat
  let hs ← possible? [] [("efficiency", e)]
  if hok : FieldCapacityCheck w v e a then
    pure ⟨w, v, e, a, hok, hs.down⟩
  else
    unless decide (0 ≤ w ∧ 0 ≤ e) do throw "width, efficiency: must not be negative"
    throw s!"rate: {showShort (FieldCapacity.rateQ w v e)} m²/h, less than the {showShort a} \
      claimed"

/-- `verifyFieldCapacity` of a certificate's JSON value. -/
def verifyFieldCapacityOfJson (j : Json) : Except String VerifiedFieldCapacity := do
  let cert ← fromJson? (α := FieldCapacityLit) j
  verifyFieldCapacity cert

/-- Parse a JSON string and `verifyFieldCapacity` it. -/
def verifyFieldCapacityJson (s : String) : Except String VerifiedFieldCapacity := do
  let j ← Json.parse s
  verifyFieldCapacityOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringFieldCapacity

open Englib.Run Englib.Cert

/-- Checks `field-capacity` certificates. -/
def checkFieldCapacity : KindCheck := .json fun j => do
  let V ← verifyFieldCapacityOfJson j
  pure ("covers",
    s!"  ({showShort (FieldCapacity.rateQ V.w V.v V.e)} m²/h; ",
    ["the field efficiency measured or taken from the method used for this machine and field",
      "the speed the soil and the operation allow"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "field-capacity", check := checkFieldCapacity }]

end Englib.Cert.Kinds.OtherEngineeringFieldCapacity
