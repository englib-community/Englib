/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Horizon

/-!
# Horizon distance certificates (JSON)

A `horizon-range` certificate claims that from a height a point at a distance is within the
geometric horizon, and so from any higher eye (`Englib.Geomatic.Horizon`): `d² ≤ 2 R h + h²`.

```json
{ "kind": "horizon-range", "radius": {...}, "height": {...}, "distance": {...} }
```

Units: m.

## Main definitions

* `Cert.HorizonRangeLit`, `Cert.VerifiedHorizonRange`, `Cert.verifyHorizonRangeJson`.

## Main statements

* `Cert.VerifiedHorizonRange.visible`: **the point is within the horizon**.

## Tags

certificate, JSON, horizon, line of sight, navigation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure HorizonRangeLit where
  /-- Must be `"horizon-range"`. -/
  kind : String
  /-- Earth radius (m). -/
  radius : RatLit
  /-- Eye height (m). -/
  height : RatLit
  /-- Distance claimed visible (m). -/
  distance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: radius and height not negative and `d² ≤ 2 R h + h²`. -/
def HorizonRangeCheck (R h d : ℚ) : Prop :=
  0 ≤ R ∧ 0 ≤ h ∧ d ^ 2 ≤ Horizon.reachSq R h

instance (R h d : ℚ) : Decidable (HorizonRangeCheck R h d) := by
  unfold HorizonRangeCheck; infer_instance

/-- A verified `horizon-range` certificate. -/
structure VerifiedHorizonRange where
  /-- Earth radius (m). -/
  R : ℚ
  /-- Eye height (m). -/
  h : ℚ
  /-- Distance claimed visible (m). -/
  d : ℚ
  /-- **Proof** of the check. -/
  ok : HorizonRangeCheck R h d

/-- **The point is within the horizon**, from this height and any higher. -/
theorem VerifiedHorizonRange.visible (V : VerifiedHorizonRange) {h' : ℚ} (h : V.h ≤ h') :
    V.d ^ 2 ≤ Horizon.reachSq V.R h' :=
  V.ok.2.2.trans (Horizon.reachSq_mono V.ok.1 V.ok.2.1 h)

/-- Validate a raw `horizon-range` certificate. -/
def verifyHorizonRange (cert : HorizonRangeLit) : Except String VerifiedHorizonRange := do
  unless cert.kind = "horizon-range" do
    throw s!"kind: expected \"horizon-range\", got \"{cert.kind}\""
  checkVector "data" #[cert.radius, cert.height, cert.distance] 3
  let R := cert.radius.toRat
  let h := cert.height.toRat
  let d := cert.distance.toRat
  if hok : HorizonRangeCheck R h d then
    pure ⟨R, h, d, hok⟩
  else
    unless decide (0 ≤ R ∧ 0 ≤ h) do throw "radius, height: must not be negative"
    throw s!"distance: {showShort (d ^ 2)} m² squared, beyond the horizon's \
      {showShort (Horizon.reachSq R h)} m². Raise the eye"

/-- Parse a JSON string and `verifyHorizonRange` it. -/
def verifyHorizonRangeJson (s : String) : Except String VerifiedHorizonRange := do
  let j ← Json.parse s
  let cert ← fromJson? (α := HorizonRangeLit) j
  verifyHorizonRange cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticHorizonRange

open Englib.Run Englib.Cert

/-- Checks `horizon-range` certificates. -/
def checkHorizonRange : KindCheck := .simple fun contents => do
  let V ← verifyHorizonRangeJson contents
  pure ("visible",
    s!"  (horizon² {showShort (Horizon.reachSq V.R V.h)} m²; ",
    ["the geometric horizon on a sphere: refraction usually lengthens it",
      "the target's own height and terrain are not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "horizon-range", check := checkHorizonRange }]

end Englib.Cert.Kinds.GeomaticHorizonRange
