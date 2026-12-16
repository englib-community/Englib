/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.Glide

/-!
# Glide reach certificates (JSON)

A `glide-reach` certificate claims that an aircraft without power, at a height `h` with a glide
ratio `E`, reaches a landing site at the distance `d`, and so from any greater height
(`Englib.Aerospace.Glide`): in still air it glides `h E`.

```json
{ "kind": "glide-reach", "height": {...}, "glideRatio": {...}, "distance": {...} }
```

Units: one length unit for the height and the distance; the glide ratio has none.

## Main definitions

* `Cert.GlideReachLit`, `Cert.VerifiedGlideReach`, `Cert.verifyGlideReachJson`.

## Main statements

* `Cert.VerifiedGlideReach.reaches`: **the aircraft reaches the site**, from this height and
  any greater one.

## Tags

certificate, JSON, glide ratio, forced landing
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure GlideReachLit where
  /-- Must be `"glide-reach"`. -/
  kind : String
  /-- Height above the landing site. -/
  height : RatLit
  /-- Glide ratio (distance per height lost). -/
  glideRatio : RatLit
  /-- Distance to the landing site. -/
  distance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive glide ratio and the distance at most `h E`. -/
def GlideReachCheck (hgt E d : ℚ) : Prop :=
  0 < E ∧ d ≤ Glide.distance hgt E

instance (hgt E d : ℚ) : Decidable (GlideReachCheck hgt E d) := by
  unfold GlideReachCheck; infer_instance

/-- A verified `glide-reach` certificate. -/
structure VerifiedGlideReach where
  /-- Height above the landing site. -/
  hgt : ℚ
  /-- Glide ratio (distance per height lost). -/
  E : ℚ
  /-- Distance to the landing site. -/
  d : ℚ
  /-- **Proof** of the check. -/
  ok : GlideReachCheck hgt E d

/-- **The aircraft reaches the site**, from this height and any greater one. -/
theorem VerifiedGlideReach.reaches (V : VerifiedGlideReach) {h' : ℚ} (hh : V.hgt ≤ h') :
    V.d ≤ Glide.distance h' V.E :=
  V.ok.2.trans (Glide.distance_mono V.ok.1.le hh)

/-- Validate a raw `glide-reach` certificate. -/
def verifyGlideReach (c : GlideReachLit) : Except String VerifiedGlideReach := do
  unless c.kind = "glide-reach" do
    throw s!"kind: expected \"glide-reach\", got \"{c.kind}\""
  checkVector "data" #[c.height, c.glideRatio, c.distance] 3
  let hgt := c.height.toRat
  let E := c.glideRatio.toRat
  let d := c.distance.toRat
  if h : GlideReachCheck hgt E d then
    pure ⟨hgt, E, d, h⟩
  else
    unless decide (0 < E) do throw "glideRatio: must be positive"
    throw s!"glide: {showShort (Glide.distance hgt E)} reached from {showShort hgt}, short of the \
      {showShort d} to the site. A height of {showShort (d / E)} reaches it"

/-- Parse a JSON string and `verifyGlideReach` it. -/
def verifyGlideReachJson (s : String) : Except String VerifiedGlideReach := do
  let j ← Json.parse s
  let c ← fromJson? (α := GlideReachLit) j
  verifyGlideReach c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceGlideReach

open Englib.Run Englib.Cert

/-- Checks `glide-reach` certificates. -/
def checkGlideReach : KindCheck := .simple fun contents => do
  let V ← verifyGlideReachJson contents
  pure ("reachable",
    s!"  ({showShort (Glide.distance V.hgt V.E)} reached; ",
    ["still air: a headwind shortens the glide",
      "the best-glide speed held; turns and flaps lose height"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "glide-reach", check := checkGlideReach }]

end Englib.Cert.Kinds.AerospaceGlideReach
