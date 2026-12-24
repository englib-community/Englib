/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.MassSensor.Defs

/-!
# Resonant mass sensor certificates (JSON)

A `mass-sensor` certificate claims that the mass added on a resonator (a quartz balance, a
nanomechanical sensor) is between two values, read from its frequency before and after
(`Englib.Nanotechnology.MassSensor`): with stiffness `k`, the added mass is
`k / ω² − k / ω₀²`, with `ω = 2 π f`.

```json
{ "kind": "mass-sensor", "stiffness": {...}, "before": {...}, "after": {...}, "minMass": {...},
  "maxMass": {...} }
```

Units: N/m, Hz, Hz, kg, kg.

## Main definitions

* `Cert.MassSensorLit`, `Cert.VerifiedMassSensor`, `Cert.verifyMassSensorJson`.

## Main statements

* `Cert.VerifiedMassSensor.mass_mem` (in `Englib.Cert.Nanotechnology.MassSensor.Meaning`): **the
  added mass is between the two values**.

## Tags

certificate, JSON, mass sensor, resonator, quartz crystal microbalance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure MassSensorLit where
  /-- Must be `"mass-sensor"`. -/
  kind : String
  /-- Effective stiffness (N/m). -/
  stiffness : RatLit
  /-- Frequency before (Hz). -/
  before : RatLit
  /-- Frequency after (Hz). -/
  after : RatLit
  /-- Smallest added mass claimed (kg). -/
  minMass : RatLit
  /-- Largest added mass claimed (kg). -/
  maxMass : RatLit
  deriving FromJson, ToJson, Repr

/-- A lower bound of `π` (Mathlib's `Real.pi_gt_d6`). -/
def sensorPiLo : Rat := 3141592 / 1000000

/-- An upper bound of `π` (Mathlib's `Real.pi_lt_d6`). -/
def sensorPiHi : Rat := 3141593 / 1000000

/-- `k / (4 f²) (1/f₁² − 1/f₀²)` without the `π²`: the added mass is this over `π²`. -/
def sensorCore (k f0 f1 : Rat) : Rat := k / 4 * (1 / f1 ^ 2 - 1 / f0 ^ 2)

/-- The check: positive stiffness, the frequency lower after than before, and the bounds of the
added mass from both bounds of `π` within the claim. -/
def MassSensorCheck (k f0 f1 lo hi : Rat) : Prop :=
  0 < k ∧ 0 < f1 ∧ f1 ≤ f0 ∧ lo * sensorPiHi ^ 2 ≤ sensorCore k f0 f1 ∧
    sensorCore k f0 f1 ≤ hi * sensorPiLo ^ 2

instance (k f0 f1 lo hi : Rat) : Decidable (MassSensorCheck k f0 f1 lo hi) := by
  unfold MassSensorCheck; infer_instance

/-- A verified `mass-sensor` certificate. -/
structure VerifiedMassSensor where
  /-- Effective stiffness (N/m). -/
  k : Rat
  /-- Frequency before (Hz). -/
  f0 : Rat
  /-- Frequency after (Hz). -/
  f1 : Rat
  /-- Smallest added mass claimed (kg). -/
  lo : Rat
  /-- Largest added mass claimed (kg). -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : MassSensorCheck k f0 f1 lo hi

/-- Validate a raw `mass-sensor` certificate. -/
def verifyMassSensor (c : MassSensorLit) : Except String VerifiedMassSensor := do
  unless c.kind = "mass-sensor" do
    throw s!"kind: expected \"mass-sensor\", got \"{c.kind}\""
  checkVector "data" #[c.stiffness, c.before, c.after, c.minMass, c.maxMass] 5
  let k := c.stiffness.toRat
  let f0 := c.before.toRat
  let f1 := c.after.toRat
  let lo := c.minMass.toRat
  let hi := c.maxMass.toRat
  if h : MassSensorCheck k f0 f1 lo hi then
    pure ⟨k, f0, f1, lo, hi, h⟩
  else
    unless decide (0 < k) do throw "stiffness: must be positive"
    unless decide (0 < f1 ∧ f1 ≤ f0) do
      throw "after: must be positive and at most the frequency before (added mass lowers it)"
    let c := sensorCore k f0 f1
    throw s!"mass: the added mass is between {showShort (c / sensorPiHi ^ 2)} and \
      {showShort (c / sensorPiLo ^ 2)} kg, not within {showShort lo} to {showShort hi} kg"

/-- `verifyMassSensor` of a certificate's JSON value. -/
def verifyMassSensorOfJson (j : Json) : Except String VerifiedMassSensor := do
  let c ← fromJson? (α := MassSensorLit) j
  verifyMassSensor c

/-- Parse a JSON string and `verifyMassSensor` it. -/
def verifyMassSensorJson (s : String) : Except String VerifiedMassSensor := do
  let j ← Json.parse s
  verifyMassSensorOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyMassSensor

open Englib.Run Englib.Cert

/-- Checks `mass-sensor` certificates. -/
def checkMassSensor : KindCheck := .json fun j => do
  let V ← verifyMassSensorOfJson j
  pure ("mass-in-range",
    s!"  (about {showShort (sensorCore V.k V.f0 V.f1 / sensorPiLo ^ 2)} kg added; ",
    ["a spring and a mass: the stiffness unchanged by the added mass",
      "the added mass rigidly attached; temperature and damping not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mass-sensor", check := checkMassSensor }]

end Englib.Cert.Kinds.NanotechnologyMassSensor
