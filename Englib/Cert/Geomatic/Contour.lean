/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Contour.Defs

/-!
# Contour certificates (JSON)

A `contour` certificate claims the height of a point between two surveyed points, found by linear
interpolation.

```json
{ "kind": "contour", "z1": {}, "z2": {}, "fraction": {}, "height": {} }
```

Units: m. `fraction` is how far the point is along the line (0 at the first point, 1 at the second).

## Main definitions

* `Cert.ContourLit`, `Cert.VerifiedContour`, `Cert.verifyContourJson`.

## Main statements

* `Cert.VerifiedContour.between` (in `Englib.Cert.Geomatic.Contour.Meaning`): **the height lies
  between the two surveyed heights**.

## Tags

certificate, JSON, contours, interpolation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ContourLit where
  /-- Must be `"contour"`. -/
  kind : String
  /-- Height of the first point (m). -/
  z1 : RatLit
  /-- Height of the second point (m). -/
  z2 : RatLit
  /-- Fraction of the way. -/
  fraction : RatLit
  /-- Height claimed (m). -/
  height : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `contour` certificate. -/
structure VerifiedContour where
  /-- Height of the first point (m). -/
  z₁ : Rat
  /-- Height of the second point (m). -/
  z₂ : Rat
  /-- Fraction of the way. -/
  t : Rat
  /-- Height claimed (m). -/
  z : Rat
  /-- **Proof** of the check. -/
  ok : 0 ≤ t ∧ t ≤ 1 ∧ Contour.heightQ z₁ z₂ t = z

/-- Validate a raw `contour` certificate. -/
def verifyContour (c : ContourLit) : Except String VerifiedContour := do
  unless c.kind = "contour" do throw s!"kind: expected \"contour\", got \"{c.kind}\""
  checkVector "data" #[c.z1, c.z2, c.fraction, c.height] 4
  let z₁ := c.z1.toRat
  let z₂ := c.z2.toRat
  let t := c.fraction.toRat
  let z := c.height.toRat
  if h : 0 ≤ t ∧ t ≤ 1 ∧ Contour.heightQ z₁ z₂ t = z then
    pure ⟨z₁, z₂, t, z, h⟩
  else
    unless decide (0 ≤ t ∧ t ≤ 1) do throw "fraction: must be between 0 and 1"
    throw s!"the height there is {showDec (Contour.heightQ z₁ z₂ t) 3} m, not {showDec z 3} m"

/-- `verifyContour` of a certificate's JSON value. -/
def verifyContourOfJson (j : Json) : Except String VerifiedContour := do
  let c ← fromJson? (α := ContourLit) j
  verifyContour c

/-- Parse a JSON string and `verifyContour` it. -/
def verifyContourJson (s : String) : Except String VerifiedContour := do
  let j ← Json.parse s
  verifyContourOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticContour

open Englib.Run Englib.Cert

/-- Checks `contour` certificates. -/
def checkContour : KindCheck := .json fun j => do
  let V ← verifyContourOfJson j
  pure ("height-exact",
    s!"  ({V.z} m; ",
    ["surveyed heights of the two points"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "contour", check := checkContour }]

end Englib.Cert.Kinds.GeomaticContour
