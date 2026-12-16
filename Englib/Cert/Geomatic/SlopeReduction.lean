/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.SlopeDistance
public import Englib.Core.Elementary.Sqrt

/-!
# Slope distance reduction certificates (JSON)

A `slope-reduction` certificate claims that a slope distance `s` measured with a height difference
`h` reduces to a horizontal distance within a range (`Englib.Geomatic.SlopeDistance`): the
horizontal distance is `√(s² − h²)`. The checker works with squares, so no square root is rounded.

```json
{ "kind": "slope-reduction", "slope": {...}, "height": {...}, "low": {...}, "high": {...} }
```

Units: one length unit.

## Main definitions

* `Cert.SlopeReductionLit`, `Cert.VerifiedSlopeReduction`, `Cert.verifySlopeReductionJson`.

## Main statements

* `Cert.VerifiedSlopeReduction.horizontal_mem`: **the horizontal distance is in the range**.

## Tags

certificate, JSON, total station, slope distance, horizontal distance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SlopeReductionLit where
  /-- Must be `"slope-reduction"`. -/
  kind : String
  /-- Slope distance. -/
  slope : RatLit
  /-- Height difference. -/
  height : RatLit
  /-- Shortest horizontal distance claimed. -/
  low : RatLit
  /-- Longest horizontal distance claimed. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ lo ≤ hi` and `lo² ≤ s² − h² ≤ hi²`. -/
def SlopeReductionCheck (s h lo hi : ℚ) : Prop :=
  0 ≤ lo ∧ 0 ≤ hi ∧ lo ^ 2 ≤ s ^ 2 - h ^ 2 ∧ s ^ 2 - h ^ 2 ≤ hi ^ 2

instance (s h lo hi : ℚ) : Decidable (SlopeReductionCheck s h lo hi) := by
  unfold SlopeReductionCheck; infer_instance

/-- A verified `slope-reduction` certificate. -/
structure VerifiedSlopeReduction where
  /-- Slope distance. -/
  s : ℚ
  /-- Height difference. -/
  h : ℚ
  /-- Shortest horizontal distance claimed. -/
  lo : ℚ
  /-- Longest horizontal distance claimed. -/
  hi : ℚ
  /-- **Proof** of the check. -/
  ok : SlopeReductionCheck s h lo hi

/-- **The horizontal distance is in the range.** -/
theorem VerifiedSlopeReduction.horizontal_mem (V : VerifiedSlopeReduction) :
    (V.lo : ℝ) ≤ SlopeDistance.horizontal V.s V.h ∧ SlopeDistance.horizontal V.s V.h ≤ V.hi := by
  obtain ⟨h0, h1, hl, hh⟩ := V.ok
  have h0' : (0 : ℝ) ≤ V.lo := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ V.hi := by exact_mod_cast h1
  have hl' : (V.lo : ℝ) ^ 2 ≤ (V.s : ℝ) ^ 2 - (V.h : ℝ) ^ 2 := by exact_mod_cast hl
  have hh' : (V.s : ℝ) ^ 2 - (V.h : ℝ) ^ 2 ≤ (V.hi : ℝ) ^ 2 := by exact_mod_cast hh
  unfold SlopeDistance.horizontal
  exact ⟨Real.le_sqrt_of_sq_le hl', Real.sqrt_le_iff.2 ⟨h1', hh'⟩⟩

/-- Validate a raw `slope-reduction` certificate. -/
def verifySlopeReduction (cert : SlopeReductionLit) : Except String VerifiedSlopeReduction := do
  unless cert.kind = "slope-reduction" do
    throw s!"kind: expected \"slope-reduction\", got \"{cert.kind}\""
  checkVector "data" #[cert.slope, cert.height, cert.low, cert.high] 4
  let s := cert.slope.toRat
  let h := cert.height.toRat
  let lo := cert.low.toRat
  let hi := cert.high.toRat
  if hok : SlopeReductionCheck s h lo hi then
    pure ⟨s, h, lo, hi, hok⟩
  else
    unless decide (0 ≤ lo ∧ 0 ≤ hi) do throw "low, high: must not be negative"
    let q := s ^ 2 - h ^ 2
    if q < 0 then throw "height: the height difference is longer than the slope distance"
    throw s!"horizontal: about {showShort (SqrtBounds.lo q)}, outside {showShort lo} to \
      {showShort hi}"

/-- Parse a JSON string and `verifySlopeReduction` it. -/
def verifySlopeReductionJson (s : String) : Except String VerifiedSlopeReduction := do
  let j ← Json.parse s
  let cert ← fromJson? (α := SlopeReductionLit) j
  verifySlopeReduction cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticSlopeReduction

open Englib.Run Englib.Cert

/-- Checks `slope-reduction` certificates. -/
def checkSlopeReduction : KindCheck := .simple fun contents => do
  let V ← verifySlopeReductionJson contents
  pure ("in-range",
    s!"  (horizontal about {showShort (SqrtBounds.lo (V.s ^ 2 - V.h ^ 2))}; ",
    ["a straight line of sight: refraction and Earth curvature matter over long lines",
      "height difference between the instrument and target heights as measured"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "slope-reduction", check := checkSlopeReduction }]

end Englib.Cert.Kinds.GeomaticSlopeReduction
