/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.Range
public import Englib.Core.Elementary.Log

/-!
# Aircraft range certificates (JSON)

A `breguet-range` certificate claims that an aircraft in cruise flies at least a given distance
(`Englib.Aerospace.Range`, the Breguet range):

```json
{ "kind": "breguet-range", "speed": {...}, "fuelConsumption": {...}, "liftToDrag": {...},
  "startWeight": {...}, "endWeight": {...}, "minRange": {...} }
```

Units: m/s, 1/s (thrust specific fuel consumption, in weight of fuel per second per unit of
thrust), no unit, N (or any one unit for both weights), m.

## Main definitions

* `Cert.RangeLit`, `Cert.VerifiedRange`, `Cert.verifyRangeJson`.

## Main statements

* `Cert.VerifiedRange.range_le`: **the aircraft flies at least the distance claimed**.

## Tags

certificate, JSON, Breguet, range, aircraft performance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RangeLit where
  /-- Must be `"breguet-range"`. -/
  kind : String
  /-- Cruise speed (m/s). -/
  speed : RatLit
  /-- Thrust specific fuel consumption (1/s). -/
  fuelConsumption : RatLit
  /-- Lift-to-drag ratio. -/
  liftToDrag : RatLit
  /-- Weight at the start of the cruise. -/
  startWeight : RatLit
  /-- Weight at the end of the cruise (same unit). -/
  endWeight : RatLit
  /-- Smallest range claimed (m). -/
  minRange : RatLit
  deriving FromJson, ToJson, Repr

/-- The number of terms of the logarithm series used by the checker. -/
def rangeTerms : ℕ := 60

/-- The weight ratio `W₀ / W₁`. -/
def rangeRatio (W₀ W₁ : ℚ) : ℚ := W₀ / W₁

/-- A lower bound of the Breguet range. -/
def rangeLo (V c LD W₀ W₁ : ℚ) : ℚ :=
  V / c * LD * LogBounds.lo (rangeRatio W₀ W₁) (LogBounds.choose (rangeRatio W₀ W₁)) rangeTerms

/-- The check: positive data, fuel burnt (`W₁ ≤ W₀`), and the lower bound of the range at least
the claim. -/
def RangeCheck (V c LD W₀ W₁ m : ℚ) : Prop :=
  0 < V ∧ 0 < c ∧ 0 < LD ∧ 0 < W₁ ∧ W₁ ≤ W₀ ∧
    LogBounds.Ok (rangeRatio W₀ W₁) (LogBounds.choose (rangeRatio W₀ W₁)) ∧
    m ≤ rangeLo V c LD W₀ W₁

instance (V c LD W₀ W₁ m : ℚ) : Decidable (RangeCheck V c LD W₀ W₁ m) := by
  unfold RangeCheck LogBounds.Ok; infer_instance

/-- A verified `breguet-range` certificate. -/
structure VerifiedRange where
  /-- Speed (m/s). -/
  V : ℚ
  /-- Fuel consumption (1/s). -/
  c : ℚ
  /-- Lift-to-drag ratio. -/
  LD : ℚ
  /-- Start weight. -/
  W₀ : ℚ
  /-- End weight. -/
  W₁ : ℚ
  /-- Range claimed (m). -/
  minRange : ℚ
  /-- **Proof** of the check. -/
  ok : RangeCheck V c LD W₀ W₁ minRange

/-- **The aircraft flies at least the distance claimed** (Breguet range, constant speed, `L/D`
and fuel consumption). -/
theorem VerifiedRange.range_le (R : VerifiedRange) :
    (R.minRange : ℝ) ≤ Range.distance R.V R.c R.LD R.W₀ R.W₁ := by
  obtain ⟨hV, hc, hLD, -, -, hok, hm⟩ := R.ok
  have hl := (LogBounds.mem hok rangeTerms).1
  have k : (0 : ℝ) ≤ (R.V : ℝ) / R.c * R.LD := by
    have : (0 : ℚ) ≤ R.V / R.c * R.LD := by positivity
    exact_mod_cast this
  have hm' : (R.minRange : ℝ) ≤ (rangeLo R.V R.c R.LD R.W₀ R.W₁ : ℚ) := by exact_mod_cast hm
  unfold rangeLo at hm'
  unfold Range.distance
  push_cast [rangeRatio] at hm' hl ⊢
  exact hm'.trans (mul_le_mul_of_nonneg_left hl k)

/-- Validate a raw `breguet-range` certificate. -/
def verifyRange (c : RangeLit) : Except String VerifiedRange := do
  unless c.kind = "breguet-range" do
    throw s!"kind: expected \"breguet-range\", got \"{c.kind}\""
  checkVector "data" #[c.speed, c.fuelConsumption, c.liftToDrag, c.startWeight, c.endWeight,
    c.minRange] 6
  let V := c.speed.toRat
  let fc := c.fuelConsumption.toRat
  let LD := c.liftToDrag.toRat
  let W₀ := c.startWeight.toRat
  let W₁ := c.endWeight.toRat
  let m := c.minRange.toRat
  if h : RangeCheck V fc LD W₀ W₁ m then
    pure ⟨V, fc, LD, W₀, W₁, m, h⟩
  else
    unless decide (0 < V ∧ 0 < fc ∧ 0 < LD ∧ 0 < W₁) do
      throw "speed, fuelConsumption, liftToDrag, endWeight: must be positive"
    unless decide (W₁ ≤ W₀) do
      throw s!"endWeight: {showShort W₁} is above the start weight {showShort W₀}: no fuel \
        is burnt"
    unless decide (LogBounds.Ok (rangeRatio W₀ W₁) (LogBounds.choose (rangeRatio W₀ W₁))) do
      throw "startWeight, endWeight: the weight ratio is outside what the logarithm bounds \
        handle"
    let lo := rangeLo V fc LD W₀ W₁
    throw s!"range: the aircraft is only shown to fly {showShort (lo / 1000)} km, less than the \
      {showShort (m / 1000)} km claimed{beyondText m lo}"

/-- Parse a JSON string and `verifyRange` it. -/
def verifyRangeJson (s : String) : Except String VerifiedRange := do
  let j ← Json.parse s
  let c ← fromJson? (α := RangeLit) j
  verifyRange c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceRange

open Englib.Run Englib.Cert

/-- Checks `breguet-range` certificates. -/
def checkRange : KindCheck := .simple fun contents => do
  let R ← verifyRangeJson contents
  let lo := rangeLo R.V R.c R.LD R.W₀ R.W₁
  pure ("range-ok",
    s!"  (at least {showShort (lo / 1000)} km, {showShort (R.minRange / 1000)} km claimed; ",
    ["constant speed, lift-to-drag ratio and fuel consumption in cruise",
      "climb, descent, wind and reserves, not included"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "breguet-range", check := checkRange }]

end Englib.Cert.Kinds.AerospaceRange
