/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Scale

/-!
# Map area certificates (JSON)

A `map-area` certificate claims that a rectangle measured `a × b` on a map at scale 1 : `S` covers a
ground area within a range (`Englib.Geomatic.Scale`): lengths grow by `S`, so areas grow by `S²`.

```json
{ "kind": "map-area", "scale": {...}, "mapLength": {...}, "mapWidth": {...}, "minArea": {...},
  "maxArea": {...} }
```

Units: one length unit on the map; its square, times the scale squared, on the ground.

## Main definitions

* `Cert.MapAreaLit`, `Cert.VerifiedMapArea`, `Cert.verifyMapAreaJson`.

## Main statements

* `Cert.VerifiedMapArea.area_mem`: **the ground rectangle has an area in the range**.

## Tags

certificate, JSON, map scale, area
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure MapAreaLit where
  /-- Must be `"map-area"`. -/
  kind : String
  /-- Scale denominator `S` of 1 : S. -/
  scale : RatLit
  /-- Length on the map. -/
  mapLength : RatLit
  /-- Width on the map. -/
  mapWidth : RatLit
  /-- Smallest ground area claimed. -/
  minArea : RatLit
  /-- Largest ground area claimed. -/
  maxArea : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the ground area `S² a b` in `[lo, hi]`. -/
def MapAreaCheck (S a b lo hi : ℚ) : Prop :=
  lo ≤ S ^ 2 * (a * b) ∧ S ^ 2 * (a * b) ≤ hi

instance (S a b lo hi : ℚ) : Decidable (MapAreaCheck S a b lo hi) := by
  unfold MapAreaCheck; infer_instance

/-- A verified `map-area` certificate. -/
structure VerifiedMapArea where
  /-- Scale denominator `S` of 1 : S. -/
  S : ℚ
  /-- Length on the map. -/
  a : ℚ
  /-- Width on the map. -/
  b : ℚ
  /-- Smallest ground area claimed. -/
  lo : ℚ
  /-- Largest ground area claimed. -/
  hi : ℚ
  /-- **Proof** of the check. -/
  ok : MapAreaCheck S a b lo hi

/-- **The ground rectangle has an area in the range.** -/
theorem VerifiedMapArea.area_mem (V : VerifiedMapArea) :
    V.lo ≤ Scale.ground V.S V.a * Scale.ground V.S V.b ∧
      Scale.ground V.S V.a * Scale.ground V.S V.b ≤ V.hi := by
  rw [Scale.area_scale]
  exact V.ok

/-- Validate a raw `map-area` certificate. -/
def verifyMapArea (c : MapAreaLit) : Except String VerifiedMapArea := do
  unless c.kind = "map-area" do
    throw s!"kind: expected \"map-area\", got \"{c.kind}\""
  checkVector "data" #[c.scale, c.mapLength, c.mapWidth, c.minArea, c.maxArea] 5
  let S := c.scale.toRat
  let a := c.mapLength.toRat
  let b := c.mapWidth.toRat
  let lo := c.minArea.toRat
  let hi := c.maxArea.toRat
  if h : MapAreaCheck S a b lo hi then
    pure ⟨S, a, b, lo, hi, h⟩
  else
    throw s!"area: {showShort (S ^ 2 * (a * b))} on the ground, outside {showShort lo} to \
      {showShort hi}. Check the scale and the units"

/-- Parse a JSON string and `verifyMapArea` it. -/
def verifyMapAreaJson (s : String) : Except String VerifiedMapArea := do
  let j ← Json.parse s
  let c ← fromJson? (α := MapAreaLit) j
  verifyMapArea c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticMapArea

open Englib.Run Englib.Cert

/-- Checks `map-area` certificates. -/
def checkMapArea : KindCheck := .simple fun contents => do
  let V ← verifyMapAreaJson contents
  pure ("in-range",
    s!"  ({showShort (V.S ^ 2 * (V.a * V.b))} on the ground; ",
    ["a flat map of a small area: projections change the scale across a large map",
      "lengths measured on a stable copy of the map"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "map-area", check := checkMapArea }]

end Englib.Cert.Kinds.GeomaticMapArea
