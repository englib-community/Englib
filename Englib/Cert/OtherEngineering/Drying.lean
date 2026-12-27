/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Drying.Defs

/-!
# Drying certificates (JSON)

A `drying-water` certificate claims that drying a batch of a product (grain, timber, food) from
one moisture content to another removes at most a given mass of water: the dry matter is kept,
so the water removed is `m (w₁ − w₂) / (1 − w₂)` (`Englib.OtherEngineering.Drying`, wet basis).

```json
{ "kind": "drying-water", "mass": {...}, "moistureIn": {...}, "moistureOut": {...}, "maxWater":
  {...} }
```

Units: kg, fractions (wet basis), kg.

## Main definitions

* `Cert.DryingLit`, `Cert.VerifiedDrying`, `Cert.verifyDryingJson`.

## Main statements

* `Cert.VerifiedDrying.removed_le` (in `Englib.Cert.OtherEngineering.Drying.Meaning`): **the water
  removed is at most the claim**, and the dry
  matter is kept.

## Tags

certificate, JSON, drying, moisture content, mass balance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DryingLit where
  /-- Must be `"drying-water"`. -/
  kind : String
  /-- Mass before drying (kg). -/
  mass : RatLit
  /-- Moisture before (wet basis). -/
  moistureIn : RatLit
  /-- Moisture after (wet basis). -/
  moistureOut : RatLit
  /-- Largest water claimed removed (kg). -/
  maxWater : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: moistures in order below 1 and the water removed at most the claim. -/
def DryingCheck (m w1 w2 Wmax : Rat) : Prop :=
  w2 ≤ w1 ∧ w1 < 1 ∧ Drying.removedQ m w1 w2 ≤ Wmax

instance (m w1 w2 Wmax : Rat) : Decidable (DryingCheck m w1 w2 Wmax) := by
  unfold DryingCheck; infer_instance

/-- A verified `drying-water` certificate. -/
structure VerifiedDrying where
  /-- Mass before drying (kg). -/
  m : Rat
  /-- Moisture before (wet basis). -/
  w1 : Rat
  /-- Moisture after (wet basis). -/
  w2 : Rat
  /-- Largest water claimed removed (kg). -/
  Wmax : Rat
  /-- **Proof** of the check. -/
  ok : DryingCheck m w1 w2 Wmax
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("mass", m), ("moistureOut", w2)]

/-- Validate a raw `drying-water` certificate. -/
def verifyDrying (c : DryingLit) : Except String VerifiedDrying := do
  unless c.kind = "drying-water" do
    throw s!"kind: expected \"drying-water\", got \"{c.kind}\""
  checkVector "data" #[c.mass, c.moistureIn, c.moistureOut, c.maxWater] 4
  let m := c.mass.toRat
  let w1 := c.moistureIn.toRat
  let w2 := c.moistureOut.toRat
  let Wmax := c.maxWater.toRat
  let hs ← possible? [("mass", m), ("moistureOut", w2)]
  if h : DryingCheck m w1 w2 Wmax then
    pure ⟨m, w1, w2, Wmax, h, hs.down⟩
  else
    unless decide (w2 ≤ w1) do throw "moistureOut: must be at most moistureIn (drying)"
    unless decide (w1 < 1) do throw "moistureIn: must be below 1"
    let got := Drying.removedQ m w1 w2
    throw s!"water: drying removes {showShort got} kg, more than the {showShort Wmax} kg claimed\
      {beyondText got Wmax}"

/-- `verifyDrying` of a certificate's JSON value. -/
def verifyDryingOfJson (j : Json) : Except String VerifiedDrying := do
  let c ← fromJson? (α := DryingLit) j
  verifyDrying c

/-- Parse a JSON string and `verifyDrying` it. -/
def verifyDryingJson (s : String) : Except String VerifiedDrying := do
  let j ← Json.parse s
  verifyDryingOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringDrying

open Englib.Run Englib.Cert

/-- Checks `drying-water` certificates. -/
def checkDrying : KindCheck := .json fun j => do
  let V ← verifyDryingOfJson j
  pure ("water-ok",
    s!"  ({showShort (Drying.removedQ V.m V.w1 V.w2)} kg of water; ",
    ["moisture on a wet basis; no dry matter lost (dust, breakage)",
      "the energy and time of drying are other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "drying-water", check := checkDrying }]

end Englib.Cert.Kinds.OtherEngineeringDrying
