/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Photogrammetry

/-!
# Ground sample distance certificates (JSON)

A `ground-sample` certificate claims that an aerial camera flown at a height sees the ground with
pixels at most a given size (`Englib.Geomatic.Photogrammetry`): the ground sample distance is
`H p / f`, with height `H`, pixel pitch `p` and focal length `f`.

```json
{ "kind": "ground-sample", "height": {...}, "pixel": {...}, "focalLength": {...}, "maxGsd": {...}
  }
```

Units: m for every value (a pixel of 4 µm is `0.000004`).

## Main definitions

* `Cert.GroundSampleLit`, `Cert.VerifiedGroundSample`, `Cert.verifyGroundSampleJson`.

## Main statements

* `Cert.VerifiedGroundSample.gsd_le`: **the pixels on the ground are at most the size
  claimed**, at this height and any lower one.

## Tags

certificate, JSON, photogrammetry, ground sample distance, drone survey
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure GroundSampleLit where
  /-- Must be `"ground-sample"`. -/
  kind : String
  /-- Flying height above the ground (m). -/
  height : RatLit
  /-- Pixel pitch of the sensor (m). -/
  pixel : RatLit
  /-- Focal length (m). -/
  focalLength : RatLit
  /-- Largest ground sample distance claimed (m). -/
  maxGsd : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the ground sample distance at most the claim. -/
def GroundSampleCheck (H p f g : ℚ) : Prop :=
  0 ≤ p ∧ 0 < f ∧ Photogrammetry.gsd H p f ≤ g

instance (H p f g : ℚ) : Decidable (GroundSampleCheck H p f g) := by
  unfold GroundSampleCheck; infer_instance

/-- A verified `ground-sample` certificate. -/
structure VerifiedGroundSample where
  /-- Flying height above the ground (m). -/
  H : ℚ
  /-- Pixel pitch of the sensor (m). -/
  p : ℚ
  /-- Focal length (m). -/
  f : ℚ
  /-- Largest ground sample distance claimed (m). -/
  g : ℚ
  /-- **Proof** of the check. -/
  ok : GroundSampleCheck H p f g

/-- **The ground sample distance is at most the claim**, at this height and any lower one. -/
theorem VerifiedGroundSample.gsd_le (V : VerifiedGroundSample) {H' : ℚ} (h : H' ≤ V.H) :
    Photogrammetry.gsd H' V.p V.f ≤ V.g := by
  obtain ⟨hp, hf, hg⟩ := V.ok
  refine le_trans ?_ hg
  unfold Photogrammetry.gsd
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hp) hf.le

/-- Validate a raw `ground-sample` certificate. -/
def verifyGroundSample (c : GroundSampleLit) : Except String VerifiedGroundSample := do
  unless c.kind = "ground-sample" do
    throw s!"kind: expected \"ground-sample\", got \"{c.kind}\""
  checkVector "data" #[c.height, c.pixel, c.focalLength, c.maxGsd] 4
  let H := c.height.toRat
  let p := c.pixel.toRat
  let f := c.focalLength.toRat
  let g := c.maxGsd.toRat
  if h : GroundSampleCheck H p f g then
    pure ⟨H, p, f, g, h⟩
  else
    unless decide (0 ≤ p) do throw "pixel: must not be negative"
    unless decide (0 < f) do throw "focalLength: must be positive"
    let got := Photogrammetry.gsd H p f
    let top := if p = 0 then "" else
      s!" Fly at most {showShort (Photogrammetry.height g p f)} m high, or use a longer lens"
    throw s!"ground sample distance: {showShort (got * 100)} cm at {showShort H} m, more than \
      the {showShort (g * 100)} cm claimed{beyondText got g}.{top}"

/-- Parse a JSON string and `verifyGroundSample` it. -/
def verifyGroundSampleJson (s : String) : Except String VerifiedGroundSample := do
  let j ← Json.parse s
  let c ← fromJson? (α := GroundSampleLit) j
  verifyGroundSample c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticGroundSample

open Englib.Run Englib.Cert

/-- Checks `ground-sample` certificates. -/
def checkGroundSample : KindCheck := .simple fun contents => do
  let V ← verifyGroundSampleJson contents
  pure ("gsd-ok",
    s!"  ({showShort (Photogrammetry.gsd V.H V.p V.f * 100)} cm per pixel at " ++
      s!"{showShort V.H} m; ",
    ["a vertical photograph over flat ground at the height given",
      "the pixel size only: blur, motion and atmosphere not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ground-sample", check := checkGroundSample }]

end Englib.Cert.Kinds.GeomaticGroundSample
