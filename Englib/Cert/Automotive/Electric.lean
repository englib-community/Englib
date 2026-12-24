/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.Electric.Defs

/-!
# Electric car range certificates (JSON)

An `ev-range` certificate claims that an electric car on one charge goes at least a given
distance at a steady speed, and at every lower speed (`Englib.Automotive.Electric`):

```json
{ "kind": "ev-range", "energy": {...}, "rolling": {...}, "drag": {...}, "speed": {...},
  "minRange": {...} }
```

Units: J (usable battery energy delivered at the wheels), N (rolling resistance), kg/m (air
drag `k` in `k v²`, that is `½ ρ C_d A`), m/s, m.

## Main definitions

* `Cert.EvRangeLit`, `Cert.VerifiedEvRange`, `Cert.verifyEvRangeJson`.

## Main statements

* `Cert.VerifiedEvRange.range_ge` (in `Englib.Cert.Automotive.Electric.Meaning`): **the car goes at
  least the distance claimed**, at the speed
  given and every lower one.

## Tags

certificate, JSON, electric vehicle, range, energy use
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EvRangeLit where
  /-- Must be `"ev-range"`. -/
  kind : String
  /-- Usable energy at the wheels (J). -/
  energy : RatLit
  /-- Rolling resistance (N). -/
  rolling : RatLit
  /-- Air drag coefficient `k` (kg/m). -/
  drag : RatLit
  /-- Steady speed (m/s), the highest of the trip. -/
  speed : RatLit
  /-- Smallest range claimed (m). -/
  minRange : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the range at the speed at least the claim. -/
def EvRangeCheck (E c k v R : Rat) : Prop :=
  0 ≤ E ∧ 0 < c ∧ 0 ≤ k ∧ 0 ≤ v ∧ R ≤ Electric.rangeQ E c k v

instance (E c k v R : Rat) : Decidable (EvRangeCheck E c k v R) := by
  unfold EvRangeCheck; infer_instance

/-- A verified `ev-range` certificate. -/
structure VerifiedEvRange where
  /-- Energy (J). -/
  E : Rat
  /-- Rolling resistance (N). -/
  c : Rat
  /-- Drag coefficient (kg/m). -/
  k : Rat
  /-- Speed (m/s). -/
  v : Rat
  /-- Range claimed (m). -/
  R : Rat
  /-- **Proof** of the check. -/
  ok : EvRangeCheck E c k v R

/-- Validate a raw `ev-range` certificate. -/
def verifyEvRange (c : EvRangeLit) : Except String VerifiedEvRange := do
  unless c.kind = "ev-range" do throw s!"kind: expected \"ev-range\", got \"{c.kind}\""
  checkVector "data" #[c.energy, c.rolling, c.drag, c.speed, c.minRange] 5
  let E := c.energy.toRat
  let r := c.rolling.toRat
  let k := c.drag.toRat
  let v := c.speed.toRat
  let R := c.minRange.toRat
  if h : EvRangeCheck E r k v R then
    pure ⟨E, r, k, v, R, h⟩
  else
    unless decide (0 ≤ E ∧ 0 ≤ k ∧ 0 ≤ v) do throw "energy, drag, speed: must not be negative"
    unless decide (0 < r) do throw "rolling: must be positive"
    let got := Electric.rangeQ E r k v
    let share := k * v ^ 2 / Electric.useQ r k v
    throw s!"range: {showShort (got / 1000)} km at {showShort (v * 36 / 10)} km/h, less than the \
      {showShort (R / 1000)} km claimed{beyondText got R}. Air drag takes \
      {showShort (share * 100)}% of the energy at this speed: driving slower helps most"

/-- `verifyEvRange` of a certificate's JSON value. -/
def verifyEvRangeOfJson (j : Json) : Except String VerifiedEvRange := do
  let c ← fromJson? (α := EvRangeLit) j
  verifyEvRange c

/-- Parse a JSON string and `verifyEvRange` it. -/
def verifyEvRangeJson (s : String) : Except String VerifiedEvRange := do
  let j ← Json.parse s
  verifyEvRangeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveElectric

open Englib.Run Englib.Cert

/-- Checks `ev-range` certificates. -/
def checkEvRange : KindCheck := .json fun j => do
  let V ← verifyEvRangeOfJson j
  pure ("range-ok",
    s!"  ({showShort (Electric.rangeQ V.E V.c V.k V.v / 1000)} km at " ++
      s!"{showShort (V.v * 36 / 10)} km/h, {showShort (V.R / 1000)} km claimed; ",
    ["steady speed on a flat road, no wind; no heating, no hills, no braking",
      "the energy delivered at the wheels (after the losses of the battery and motor)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ev-range", check := checkEvRange }]

end Englib.Cert.Kinds.AutomotiveElectric
