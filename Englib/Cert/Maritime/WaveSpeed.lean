/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic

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

* `Cert.VerifiedWaveSpeed.in_range` (in `Englib.Cert.Maritime.WaveSpeed.Meaning`): **the crests
  travel at a speed in the range claimed**.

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
def WaveSpeedCheck (g kw lo hi : Rat) : Prop :=
  0 ≤ g ∧ 0 < kw ∧ 0 ≤ lo ∧ 0 ≤ hi ∧ lo ^ 2 ≤ g / kw ∧ g / kw ≤ hi ^ 2

instance (g kw lo hi : Rat) : Decidable (WaveSpeedCheck g kw lo hi) := by
  unfold WaveSpeedCheck; infer_instance

/-- A verified `wave-speed` certificate. -/
structure VerifiedWaveSpeed where
  /-- Acceleration of gravity (m/s²). -/
  g : Rat
  /-- Wave number (rad/m). -/
  kw : Rat
  /-- Lowest speed claimed (m/s). -/
  lo : Rat
  /-- Highest speed claimed (m/s). -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : WaveSpeedCheck g kw lo hi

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

/-- `verifyWaveSpeed` of a certificate's JSON value. -/
def verifyWaveSpeedOfJson (j : Json) : Except String VerifiedWaveSpeed := do
  let cert ← fromJson? (α := WaveSpeedLit) j
  verifyWaveSpeed cert

/-- Parse a JSON string and `verifyWaveSpeed` it. -/
def verifyWaveSpeedJson (s : String) : Except String VerifiedWaveSpeed := do
  let j ← Json.parse s
  verifyWaveSpeedOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeWaveSpeed

open Englib.Run Englib.Cert

/-- Checks `wave-speed` certificates. -/
def checkWaveSpeed : KindCheck := .json fun j => do
  let V ← verifyWaveSpeedOfJson j
  pure ("in-range",
    s!"  (speed² {showShort (V.g / V.kw)} m²/s²; ",
    ["deep water (depth more than about half a wavelength) and small, linear waves",
      "the group speed, at which energy travels, is half of this"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "wave-speed", check := checkWaveSpeed }]

end Englib.Cert.Kinds.MaritimeWaveSpeed
