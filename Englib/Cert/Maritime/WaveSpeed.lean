/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Waves

/-!
# Deep-water wave speed certificates (JSON)

A `wave-speed` certificate claims that deep-water waves of a wave number travel at a speed in a
range (`Englib.Maritime.Waves`): the crest speed `ω / k` has the square `g / k`.

```json
{ "kind": "wave-speed", "gravity": {...}, "waveNumber": {...}, "low": {...}, "high": {...} }
```

Units: m/s², rad/m, m/s.

## Main definitions

* `Cert.WaveSpeedLit`, `Cert.VerifiedWaveSpeed`, `Cert.verifyWaveSpeedJson`.

## Main statements

* `Cert.VerifiedWaveSpeed.in_range`: **the crests travel at a speed in the range claimed**.

## Tags

certificate, JSON, ocean waves, dispersion, phase speed
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WaveSpeedLit where
  /-- Must be `"wave-speed"`. -/
  kind : String
  /-- Acceleration of gravity (m/s²). -/
  gravity : RatLit
  /-- Wave number (rad/m). -/
  waveNumber : RatLit
  /-- Lowest speed claimed (m/s). -/
  low : RatLit
  /-- Highest speed claimed (m/s). -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: data not negative, positive wave number, `lo² ≤ g / k ≤ hi²`. -/
def WaveSpeedCheck (g kw lo hi : ℚ) : Prop :=
  0 ≤ g ∧ 0 < kw ∧ 0 ≤ lo ∧ 0 ≤ hi ∧ lo ^ 2 ≤ g / kw ∧ g / kw ≤ hi ^ 2

instance (g kw lo hi : ℚ) : Decidable (WaveSpeedCheck g kw lo hi) := by
  unfold WaveSpeedCheck; infer_instance

/-- A verified `wave-speed` certificate. -/
structure VerifiedWaveSpeed where
  /-- Acceleration of gravity (m/s²). -/
  g : ℚ
  /-- Wave number (rad/m). -/
  kw : ℚ
  /-- Lowest speed claimed (m/s). -/
  lo : ℚ
  /-- Highest speed claimed (m/s). -/
  hi : ℚ
  /-- **Proof** of the check. -/
  ok : WaveSpeedCheck g kw lo hi

/-- **The crests travel at a speed in the range claimed.** -/
theorem VerifiedWaveSpeed.in_range (V : VerifiedWaveSpeed) :
    (V.lo : ℝ) ≤ Waves.frequency V.g V.kw / V.kw ∧ Waves.frequency V.g V.kw / V.kw ≤ V.hi := by
  obtain ⟨hg, hk, hlo, hhi, h1, h2⟩ := V.ok
  have hg' : (0 : ℝ) ≤ V.g := by exact_mod_cast hg
  have hk' : (0 : ℝ) < V.kw := by exact_mod_cast hk
  have e := Waves.speed_sq hg' hk'
  have c0 : 0 ≤ Waves.frequency V.g V.kw / V.kw := div_nonneg (Real.sqrt_nonneg _) hk'.le
  have a1 : ((V.lo ^ 2 : ℚ) : ℝ) ≤ ((V.g / V.kw : ℚ) : ℝ) := by exact_mod_cast h1
  have a2 : ((V.g / V.kw : ℚ) : ℝ) ≤ ((V.hi ^ 2 : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at a1 a2
  have hlo' : (0 : ℝ) ≤ V.lo := by exact_mod_cast hlo
  have hhi' : (0 : ℝ) ≤ V.hi := by exact_mod_cast hhi
  rw [← e] at a1 a2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Validate a raw `wave-speed` certificate. -/
def verifyWaveSpeed (cert : WaveSpeedLit) : Except String VerifiedWaveSpeed := do
  unless cert.kind = "wave-speed" do
    throw s!"kind: expected \"wave-speed\", got \"{cert.kind}\""
  checkVector "data" #[cert.gravity, cert.waveNumber, cert.low, cert.high] 4
  let g := cert.gravity.toRat
  let kw := cert.waveNumber.toRat
  let lo := cert.low.toRat
  let hi := cert.high.toRat
  if hok : WaveSpeedCheck g kw lo hi then
    pure ⟨g, kw, lo, hi, hok⟩
  else
    unless decide (0 ≤ g ∧ 0 ≤ lo ∧ 0 ≤ hi) do throw "gravity, low, high: must not be negative"
    unless decide (0 < kw) do throw "waveNumber: must be positive"
    throw s!"speed: its square is {showShort (g / kw)} m²/s², outside {showShort (lo ^ 2)} to \
      {showShort (hi ^ 2)}"

/-- Parse a JSON string and `verifyWaveSpeed` it. -/
def verifyWaveSpeedJson (s : String) : Except String VerifiedWaveSpeed := do
  let j ← Json.parse s
  let cert ← fromJson? (α := WaveSpeedLit) j
  verifyWaveSpeed cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeWaveSpeed

open Englib.Run Englib.Cert

/-- Checks `wave-speed` certificates. -/
def checkWaveSpeed : KindCheck := .simple fun contents => do
  let V ← verifyWaveSpeedJson contents
  pure ("in-range",
    s!"  (speed² {showShort (V.g / V.kw)} m²/s²; ",
    ["deep water (depth more than about half a wavelength) and small, linear waves",
      "the group speed, at which energy travels, is half of this"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "wave-speed", check := checkWaveSpeed }]

end Englib.Cert.Kinds.MaritimeWaveSpeed
