/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.MassSensor
public import Mathlib.Analysis.Real.Pi.Bounds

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

* `Cert.VerifiedMassSensor.mass_mem`: **the added mass is between the two values**.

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
def sensorPiLo : ℚ := 3141592 / 1000000

/-- An upper bound of `π` (Mathlib's `Real.pi_lt_d6`). -/
def sensorPiHi : ℚ := 3141593 / 1000000

/-- `k / (4 f²) (1/f₁² − 1/f₀²)` without the `π²`: the added mass is this over `π²`. -/
def sensorCore (k f0 f1 : ℚ) : ℚ := k / 4 * (1 / f1 ^ 2 - 1 / f0 ^ 2)

/-- The real added mass, read from the frequencies in Hz. -/
noncomputable def sensorMass (k f0 f1 : ℚ) : ℝ :=
  MassSensor.added (k : ℝ) ((2 * Real.pi * f1) ^ 2) ((2 * Real.pi * f0) ^ 2)

/-- The added mass is the core over `π²`. -/
lemma sensorMass_eq (k f0 f1 : ℚ) :
    sensorMass k f0 f1 = (sensorCore k f0 f1 : ℝ) / Real.pi ^ 2 := by
  have : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold sensorMass sensorCore MassSensor.added
  push_cast
  rcases eq_or_ne (f0 : ℝ) 0 with h0 | h0 <;> rcases eq_or_ne (f1 : ℝ) 0 with h1 | h1 <;>
    simp [h0, h1] <;> field_simp <;> ring

/-- The check: positive stiffness, the frequency lower after than before, and the bounds of the
added mass from both bounds of `π` within the claim. -/
def MassSensorCheck (k f0 f1 lo hi : ℚ) : Prop :=
  0 < k ∧ 0 < f1 ∧ f1 ≤ f0 ∧ lo * sensorPiHi ^ 2 ≤ sensorCore k f0 f1 ∧
    sensorCore k f0 f1 ≤ hi * sensorPiLo ^ 2

instance (k f0 f1 lo hi : ℚ) : Decidable (MassSensorCheck k f0 f1 lo hi) := by
  unfold MassSensorCheck; infer_instance

/-- A verified `mass-sensor` certificate. -/
structure VerifiedMassSensor where
  /-- Effective stiffness (N/m). -/
  k : ℚ
  /-- Frequency before (Hz). -/
  f0 : ℚ
  /-- Frequency after (Hz). -/
  f1 : ℚ
  /-- Smallest added mass claimed (kg). -/
  lo : ℚ
  /-- Largest added mass claimed (kg). -/
  hi : ℚ
  /-- **Proof** of the check. -/
  ok : MassSensorCheck k f0 f1 lo hi

/-- **The added mass is between the two values.** -/
theorem VerifiedMassSensor.mass_mem (V : VerifiedMassSensor) :
    (V.lo : ℝ) ≤ sensorMass V.k V.f0 V.f1 ∧ sensorMass V.k V.f0 V.f1 ≤ V.hi := by
  obtain ⟨hk, hf1, hf, hlo, hhi⟩ := V.ok
  have pl : (sensorPiLo : ℝ) < Real.pi := by
    have := Real.pi_gt_d6
    simp only [sensorPiLo]; push_cast; linarith
  have ph : Real.pi < (sensorPiHi : ℝ) := by
    have := Real.pi_lt_d6
    simp only [sensorPiHi]; push_cast; linarith
  have p0 : (0 : ℝ) < sensorPiLo := by simp only [sensorPiLo]; norm_num
  have hc : (0 : ℚ) ≤ sensorCore V.k V.f0 V.f1 := by
    unfold sensorCore
    have : 1 / V.f0 ^ 2 ≤ 1 / V.f1 ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hf1.le hf 2)
    have : (0 : ℚ) ≤ V.k / 4 := by positivity
    nlinarith
  have hc' : (0 : ℝ) ≤ (sensorCore V.k V.f0 V.f1 : ℝ) := by exact_mod_cast hc
  have hlo' : (V.lo : ℝ) * sensorPiHi ^ 2 ≤ sensorCore V.k V.f0 V.f1 := by exact_mod_cast hlo
  have hhi' : (sensorCore V.k V.f0 V.f1 : ℝ) ≤ V.hi * sensorPiLo ^ 2 := by exact_mod_cast hhi
  have hp : (0 : ℝ) < Real.pi ^ 2 := by positivity
  rw [sensorMass_eq]
  constructor
  · rw [le_div_iff₀ hp]
    rcases le_or_gt (V.lo : ℝ) 0 with hl | hl
    · nlinarith
    · nlinarith [pow_le_pow_left₀ Real.pi_pos.le ph.le 2]
  · rw [div_le_iff₀ hp]
    have : (0 : ℝ) ≤ V.hi := by
      have := sq_nonneg (sensorPiLo : ℝ)
      nlinarith [pow_pos p0 2]
    nlinarith [pow_le_pow_left₀ p0.le pl.le 2]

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

/-- Parse a JSON string and `verifyMassSensor` it. -/
def verifyMassSensorJson (s : String) : Except String VerifiedMassSensor := do
  let j ← Json.parse s
  let c ← fromJson? (α := MassSensorLit) j
  verifyMassSensor c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyMassSensor

open Englib.Run Englib.Cert

/-- Checks `mass-sensor` certificates. -/
def checkMassSensor : KindCheck := .simple fun contents => do
  let V ← verifyMassSensorJson contents
  pure ("mass-in-range",
    s!"  (about {showShort (sensorCore V.k V.f0 V.f1 / sensorPiLo ^ 2)} kg added; ",
    ["a spring and a mass: the stiffness unchanged by the added mass",
      "the added mass rigidly attached; temperature and damping not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mass-sensor", check := checkMassSensor }]

end Englib.Cert.Kinds.NanotechnologyMassSensor
