/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.OEE.Defs

/-!
# Overall equipment effectiveness certificates (JSON)

An `equipment-effectiveness` certificate claims that a machine's overall equipment effectiveness
(OEE) is at least a given value (`Englib.Manufacturing.OEE`): it is the product of availability,
performance and quality, and never above any of the three.

```json
{ "kind": "equipment-effectiveness", "availability": {...}, "performance": {...}, "quality":
  {...}, "minOee": {...} }
```

Units: fractions.

## Main definitions

* `Cert.EffectivenessLit`, `Cert.VerifiedEffectiveness`, `Cert.verifyEffectivenessJson`.

## Main statements

* `Cert.VerifiedEffectiveness.oee_ge` (in `Englib.Cert.Manufacturing.Effectiveness.Meaning`): **the
  OEE is at least the claim**.

## Tags

certificate, JSON, OEE, availability, performance, quality
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EffectivenessLit where
  /-- Must be `"equipment-effectiveness"`. -/
  kind : String
  /-- Availability. -/
  availability : RatLit
  /-- Performance. -/
  performance : RatLit
  /-- Quality. -/
  quality : RatLit
  /-- Smallest OEE claimed. -/
  minOee : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: each factor between 0 and 1 and the product at least the claim. -/
def EffectivenessCheck (a p q m : Rat) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ m ≤ OEE.oeeQ a p q

instance (a p q m : Rat) : Decidable (EffectivenessCheck a p q m) := by
  unfold EffectivenessCheck; infer_instance

/-- A verified `equipment-effectiveness` certificate. -/
structure VerifiedEffectiveness where
  /-- Availability. -/
  a : Rat
  /-- Performance. -/
  p : Rat
  /-- Quality. -/
  q : Rat
  /-- Smallest OEE claimed. -/
  m : Rat
  /-- **Proof** of the check. -/
  ok : EffectivenessCheck a p q m

/-- Validate a raw `equipment-effectiveness` certificate. -/
def verifyEffectiveness (cert : EffectivenessLit) : Except String VerifiedEffectiveness := do
  unless cert.kind = "equipment-effectiveness" do
    throw s!"kind: expected \"equipment-effectiveness\", got \"{cert.kind}\""
  checkVector "data" #[cert.availability, cert.performance, cert.quality, cert.minOee] 4
  let a := cert.availability.toRat
  let p := cert.performance.toRat
  let q := cert.quality.toRat
  let m := cert.minOee.toRat
  if hok : EffectivenessCheck a p q m then
    pure ⟨a, p, q, m, hok⟩
  else
    unless decide (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1) do
      throw "availability, performance, quality: each must be between 0 and 1"
    throw s!"OEE: {showShort (OEE.oeeQ a p q * 100)}%, less than the {showShort (m * 100)}% \
      claimed. The lowest factor is {showShort (min (min a p) q * 100)}%"

/-- `verifyEffectiveness` of a certificate's JSON value. -/
def verifyEffectivenessOfJson (j : Json) : Except String VerifiedEffectiveness := do
  let cert ← fromJson? (α := EffectivenessLit) j
  verifyEffectiveness cert

/-- Parse a JSON string and `verifyEffectiveness` it. -/
def verifyEffectivenessJson (s : String) : Except String VerifiedEffectiveness := do
  let j ← Json.parse s
  verifyEffectivenessOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingEffectiveness

open Englib.Run Englib.Cert

/-- Checks `equipment-effectiveness` certificates. -/
def checkEffectiveness : KindCheck := .json fun j => do
  let V ← verifyEffectivenessOfJson j
  pure ("oee-ok",
    s!"  (OEE {showShort (OEE.oeeQ V.a V.p V.q * 100)}%; ",
    ["the three factors measured over the same planned time",
      "ideal cycle time from the machine's rating, not from its best run"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "equipment-effectiveness", check := checkEffectiveness }]

end Englib.Cert.Kinds.ManufacturingEffectiveness
