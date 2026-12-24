/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.SterileInsect.Defs

/-!
# Sterile insect release certificates (JSON)

A `sterile-release` certificate claims that releasing sterile males keeps the share of fertile
matings at most a value, and so with any larger release
(`Englib.EnvironmentalBiotech.SterileInsect`): `W / (W + S)`.

```json
{ "kind": "sterile-release", "wild": {...}, "sterile": {...}, "maxFertile": {...} }
```

Units: insects per area (any consistent count).

## Main definitions

* `Cert.SterileReleaseLit`, `Cert.VerifiedSterileRelease`, `Cert.verifySterileReleaseJson`.

## Main statements

* `Cert.VerifiedSterileRelease.within` (in
  `Englib.Cert.EnvironmentalBiotech.SterileInsect.Meaning`): **at most the share of fertile matings
  claimed**.

## Tags

certificate, JSON, sterile insect technique, biological control, release ratio
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SterileReleaseLit where
  /-- Must be `"sterile-release"`. -/
  kind : String
  /-- Wild males. -/
  wild : RatLit
  /-- Sterile males released. -/
  sterile : RatLit
  /-- Largest share of fertile matings claimed. -/
  maxFertile : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: wild males not negative, a positive total and the share at most the claim. -/
def SterileReleaseCheck (W S f : Rat) : Prop :=
  0 ≤ W ∧ 0 < W + S ∧ SterileInsect.fertileQ W S ≤ f

instance (W S f : Rat) : Decidable (SterileReleaseCheck W S f) := by
  unfold SterileReleaseCheck; infer_instance

/-- A verified `sterile-release` certificate. -/
structure VerifiedSterileRelease where
  /-- Wild males. -/
  W : Rat
  /-- Sterile males released. -/
  S : Rat
  /-- Largest share of fertile matings claimed. -/
  f : Rat
  /-- **Proof** of the check. -/
  ok : SterileReleaseCheck W S f

/-- Validate a raw `sterile-release` certificate. -/
def verifySterileRelease (cert : SterileReleaseLit) : Except String VerifiedSterileRelease := do
  unless cert.kind = "sterile-release" do
    throw s!"kind: expected \"sterile-release\", got \"{cert.kind}\""
  checkVector "data" #[cert.wild, cert.sterile, cert.maxFertile] 3
  let W := cert.wild.toRat
  let S := cert.sterile.toRat
  let f := cert.maxFertile.toRat
  if hok : SterileReleaseCheck W S f then
    pure ⟨W, S, f, hok⟩
  else
    unless decide (0 ≤ W) do throw "wild: must not be negative"
    unless decide (0 < W + S) do throw "wild, sterile: the total must be positive"
    throw s!"fertile: {showShort (SterileInsect.fertileQ W S * 100)}%, above the \
      {showShort (f * 100)}% \
      claimed"

/-- `verifySterileRelease` of a certificate's JSON value. -/
def verifySterileReleaseOfJson (j : Json) : Except String VerifiedSterileRelease := do
  let cert ← fromJson? (α := SterileReleaseLit) j
  verifySterileRelease cert

/-- Parse a JSON string and `verifySterileRelease` it. -/
def verifySterileReleaseJson (s : String) : Except String VerifiedSterileRelease := do
  let j ← Json.parse s
  verifySterileReleaseOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechSterileInsect

open Englib.Run Englib.Cert

/-- Checks `sterile-release` certificates. -/
def checkSterileRelease : KindCheck := .json fun j => do
  let V ← verifySterileReleaseOfJson j
  pure ("within",
    s!"  (fertile {showShort (SterileInsect.fertileQ V.W V.S * 100)}%; ",
    ["equal competitiveness and full mixing: released males are often less competitive",
      "the share needed to suppress a population comes from the programme's own studies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sterile-release", check := checkSterileRelease }]

end Englib.Cert.Kinds.EnvironmentalBiotechSterileInsect
