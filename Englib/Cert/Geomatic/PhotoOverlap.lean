/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Overlap

/-!
# Aerial photo overlap certificates (JSON)

A `photo-overlap` certificate claims that aerial photographs overlap forward by at least a share,
and so when flown higher (`Englib.Geomatic.Overlap`): `1 − B f / (s H)`.

```json
{ "kind": "photo-overlap", "base": {...}, "side": {...}, "height": {...}, "focal": {...},
  "minOverlap": {...} }
```

Units: m, mm (image side and focal length in the same unit).

## Main definitions

* `Cert.PhotoOverlapLit`, `Cert.VerifiedPhotoOverlap`, `Cert.verifyPhotoOverlapJson`.

## Main statements

* `Cert.VerifiedPhotoOverlap.covers`: **the photographs overlap at least as claimed**.

## Tags

certificate, JSON, photogrammetry, forward overlap, flight planning
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PhotoOverlapLit where
  /-- Must be `"photo-overlap"`. -/
  kind : String
  /-- Air base (m). -/
  base : RatLit
  /-- Image side along the flight (mm). -/
  side : RatLit
  /-- Flying height (m). -/
  height : RatLit
  /-- Focal length (mm). -/
  focal : RatLit
  /-- Smallest overlap claimed. -/
  minOverlap : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `B f ≥ 0`, positive image side and height, overlap at least the claim. -/
def PhotoOverlapCheck (B s H f p : ℚ) : Prop :=
  0 ≤ B * f ∧ 0 < s ∧ 0 < H ∧ p ≤ Overlap.overlap B s H f

instance (B s H f p : ℚ) : Decidable (PhotoOverlapCheck B s H f p) := by
  unfold PhotoOverlapCheck; infer_instance

/-- A verified `photo-overlap` certificate. -/
structure VerifiedPhotoOverlap where
  /-- Air base (m). -/
  B : ℚ
  /-- Image side along the flight (mm). -/
  s : ℚ
  /-- Flying height (m). -/
  H : ℚ
  /-- Focal length (mm). -/
  f : ℚ
  /-- Smallest overlap claimed. -/
  p : ℚ
  /-- **Proof** of the check. -/
  ok : PhotoOverlapCheck B s H f p

/-- **The photographs overlap at least as claimed**, and so when flown higher. -/
theorem VerifiedPhotoOverlap.covers (V : VerifiedPhotoOverlap) {H' : ℚ} (h : V.H ≤ H') :
    V.p ≤ Overlap.overlap V.B V.s H' V.f := by
  obtain ⟨hb, hs, hH, hp⟩ := V.ok
  exact hp.trans (Overlap.overlap_mono hb hs hH h)

/-- Validate a raw `photo-overlap` certificate. -/
def verifyPhotoOverlap (cert : PhotoOverlapLit) : Except String VerifiedPhotoOverlap := do
  unless cert.kind = "photo-overlap" do
    throw s!"kind: expected \"photo-overlap\", got \"{cert.kind}\""
  checkVector "data" #[cert.base, cert.side, cert.height, cert.focal, cert.minOverlap] 5
  let B := cert.base.toRat
  let s := cert.side.toRat
  let H := cert.height.toRat
  let f := cert.focal.toRat
  let p := cert.minOverlap.toRat
  if hok : PhotoOverlapCheck B s H f p then
    pure ⟨B, s, H, f, p, hok⟩
  else
    unless decide (0 ≤ B * f) do throw "base, focal: must not be negative"
    unless decide (0 < s ∧ 0 < H) do throw "side, height: must be positive"
    throw s!"overlap: {showShort (Overlap.overlap B s H f * 100)}%, below the \
      {showShort (p * 100)}% \
      claimed. A shorter base raises it"

/-- Parse a JSON string and `verifyPhotoOverlap` it. -/
def verifyPhotoOverlapJson (s : String) : Except String VerifiedPhotoOverlap := do
  let j ← Json.parse s
  let cert ← fromJson? (α := PhotoOverlapLit) j
  verifyPhotoOverlap cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticPhotoOverlap

open Englib.Run Englib.Cert

/-- Checks `photo-overlap` certificates. -/
def checkPhotoOverlap : KindCheck := .simple fun contents => do
  let V ← verifyPhotoOverlapJson contents
  pure ("covers",
    s!"  (overlap {showShort (Overlap.overlap V.B V.s V.H V.f * 100)}%; ",
    ["vertical photographs over flat ground: relief and tilt change the overlap",
      "the overlap required comes from the mapping specification used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "photo-overlap", check := checkPhotoOverlap }]

end Englib.Cert.Kinds.GeomaticPhotoOverlap
