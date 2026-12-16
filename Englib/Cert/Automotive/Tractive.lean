/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.Gearing

/-!
# Tractive force certificates (JSON)

A `tractive-force` certificate claims that an engine or motor torque, through an overall gear ratio
and a driveline efficiency, pushes a vehicle with at least a given force at the wheels, and so in
every lower gear (`Englib.Automotive.Gearing`): the force is `T G η / r`.

```json
{ "kind": "tractive-force", "torque": {...}, "ratio": {...}, "efficiency": {...}, "wheelRadius":
  {...}, "minForce": {...} }
```

Units: N·m, the ratio and the efficiency have none, m, N.

## Main definitions

* `Cert.TractiveLit`, `Cert.VerifiedTractive`, `Cert.verifyTractiveJson`.

## Main statements

* `Cert.VerifiedTractive.force_ge`: **the force at the wheels is at least the claim**, with this
  ratio and any higher one.

## Tags

certificate, JSON, gear ratio, tractive force, driveline
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TractiveLit where
  /-- Must be `"tractive-force"`. -/
  kind : String
  /-- Engine or motor torque (N·m). -/
  torque : RatLit
  /-- Overall gear ratio. -/
  ratio : RatLit
  /-- Driveline efficiency. -/
  efficiency : RatLit
  /-- Rolling radius of the driven wheels (m). -/
  wheelRadius : RatLit
  /-- Smallest force claimed at the wheels (N). -/
  minForce : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the force at least the claim. -/
def TractiveCheck (T G eta r F : ℚ) : Prop :=
  0 ≤ T ∧ 0 ≤ eta ∧ eta ≤ 1 ∧ 0 < r ∧ F ≤ Gearing.force T G eta r

instance (T G eta r F : ℚ) : Decidable (TractiveCheck T G eta r F) := by
  unfold TractiveCheck; infer_instance

/-- A verified `tractive-force` certificate. -/
structure VerifiedTractive where
  /-- Engine or motor torque (N·m). -/
  T : ℚ
  /-- Overall gear ratio. -/
  G : ℚ
  /-- Driveline efficiency. -/
  eta : ℚ
  /-- Rolling radius of the driven wheels (m). -/
  r : ℚ
  /-- Smallest force claimed at the wheels (N). -/
  F : ℚ
  /-- **Proof** of the check. -/
  ok : TractiveCheck T G eta r F

/-- **The force at the wheels is at least the claim**, with this ratio and any higher one. -/
theorem VerifiedTractive.force_ge (V : VerifiedTractive) {G' : ℚ} (h : V.G ≤ G') :
    V.F ≤ Gearing.force V.T G' V.eta V.r :=
  V.ok.2.2.2.2.trans (Gearing.force_mono V.ok.1 V.ok.2.1 V.ok.2.2.2.1 h)

/-- Validate a raw `tractive-force` certificate. -/
def verifyTractive (c : TractiveLit) : Except String VerifiedTractive := do
  unless c.kind = "tractive-force" do
    throw s!"kind: expected \"tractive-force\", got \"{c.kind}\""
  checkVector "data" #[c.torque, c.ratio, c.efficiency, c.wheelRadius, c.minForce] 5
  let T := c.torque.toRat
  let G := c.ratio.toRat
  let eta := c.efficiency.toRat
  let r := c.wheelRadius.toRat
  let F := c.minForce.toRat
  if h : TractiveCheck T G eta r F then
    pure ⟨T, G, eta, r, F, h⟩
  else
    unless decide (0 ≤ T ∧ 0 ≤ eta) do throw "torque, efficiency: must not be negative"
    unless decide (eta ≤ 1) do throw "efficiency: must be at most 1"
    unless decide (0 < r) do throw "wheelRadius: must be positive"
    let got := Gearing.force T G eta r
    let need := if T * eta = 0 then "" else s!" A ratio of {showShort (F * r / (T * eta))} gives it"
    throw s!"force: {showShort got} N, less than the {showShort F} N claimed\
      {beyondText got F}.{need}"

/-- Parse a JSON string and `verifyTractive` it. -/
def verifyTractiveJson (s : String) : Except String VerifiedTractive := do
  let j ← Json.parse s
  let c ← fromJson? (α := TractiveLit) j
  verifyTractive c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveTractive

open Englib.Run Englib.Cert

/-- Checks `tractive-force` certificates. -/
def checkTractive : KindCheck := .simple fun contents => do
  let V ← verifyTractiveJson contents
  pure ("force-ok",
    s!"  ({showShort (Gearing.force V.T V.G V.eta V.r)} N; ",
    ["the torque available at this engine speed",
      "grip is another check: the tyres may slip before"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "tractive-force", check := checkTractive }]

end Englib.Cert.Kinds.AutomotiveTractive
