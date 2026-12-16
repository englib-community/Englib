/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Passage

/-!
# Passage time certificates (JSON)

A `passage-time` certificate claims that a ship covers a distance within a time with a steady
current along its track, and so at any higher speed (`Englib.Maritime.Passage`): the time is `d / (v
+ c)`; it arrives on time exactly when `v ≥ d / T − c`.

```json
{ "kind": "passage-time", "distance": {...}, "speed": {...}, "current": {...}, "maxTime": {...} }
```

Units: nautical miles, knots, hours (or any consistent set); a current against the ship is negative.

## Main definitions

* `Cert.PassageTimeLit`, `Cert.VerifiedPassageTime`, `Cert.verifyPassageTimeJson`.

## Main statements

* `Cert.VerifiedPassageTime.on_time`: **the ship arrives within the time claimed**, at this speed
  and any higher one.

## Tags

certificate, JSON, passage planning, current, ship speed
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PassageTimeLit where
  /-- Must be `"passage-time"`. -/
  kind : String
  /-- Distance. -/
  distance : RatLit
  /-- Speed through the water. -/
  speed : RatLit
  /-- Current along the track (negative against). -/
  current : RatLit
  /-- Largest time claimed. -/
  maxTime : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: progress over the ground, a positive time, and `d / (v + c) ≤ T`. -/
def PassageTimeCheck (d v c T : ℚ) : Prop :=
  0 ≤ d ∧ 0 < v + c ∧ 0 < T ∧ Passage.time d v c ≤ T

instance (d v c T : ℚ) : Decidable (PassageTimeCheck d v c T) := by
  unfold PassageTimeCheck; infer_instance

/-- A verified `passage-time` certificate. -/
structure VerifiedPassageTime where
  /-- Distance. -/
  d : ℚ
  /-- Speed through the water. -/
  v : ℚ
  /-- Current along the track (negative against). -/
  c : ℚ
  /-- Largest time claimed. -/
  T : ℚ
  /-- **Proof** of the check. -/
  ok : PassageTimeCheck d v c T

/-- **The ship arrives within the time claimed**, at this speed and any higher one. -/
theorem VerifiedPassageTime.on_time (V : VerifiedPassageTime) {w : ℚ} (h : V.v ≤ w) :
    Passage.time V.d w V.c ≤ V.T :=
  (Passage.time_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2.2

/-- Validate a raw `passage-time` certificate. -/
def verifyPassageTime (cert : PassageTimeLit) : Except String VerifiedPassageTime := do
  unless cert.kind = "passage-time" do
    throw s!"kind: expected \"passage-time\", got \"{cert.kind}\""
  checkVector "data" #[cert.distance, cert.speed, cert.current, cert.maxTime] 4
  let d := cert.distance.toRat
  let v := cert.speed.toRat
  let c := cert.current.toRat
  let T := cert.maxTime.toRat
  if hok : PassageTimeCheck d v c T then
    pure ⟨d, v, c, T, hok⟩
  else
    unless decide (0 ≤ d) do throw "distance: must not be negative"
    unless decide (0 < v + c) do throw "speed: the ship makes no progress against the current"
    unless decide (0 < T) do throw "maxTime: must be positive"
    throw s!"passage: {showShort (Passage.time d v c)} h, more than the {showShort T} h claimed. \
      A speed of {showShort (d / T - c)} arrives on time"

/-- Parse a JSON string and `verifyPassageTime` it. -/
def verifyPassageTimeJson (s : String) : Except String VerifiedPassageTime := do
  let j ← Json.parse s
  let cert ← fromJson? (α := PassageTimeLit) j
  verifyPassageTime cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimePassageTime

open Englib.Run Englib.Cert

/-- Checks `passage-time` certificates. -/
def checkPassageTime : KindCheck := .simple fun contents => do
  let V ← verifyPassageTimeJson contents
  pure ("on-time",
    s!"  ({showShort (Passage.time V.d V.v V.c)} h; ",
    ["a steady current along the track; cross currents and leeway lengthen the passage",
      "speed through the water held the whole way"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "passage-time", check := checkPassageTime }]

end Englib.Cert.Kinds.MaritimePassageTime
