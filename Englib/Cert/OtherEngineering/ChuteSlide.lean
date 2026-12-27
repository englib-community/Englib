/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Chute.Defs

/-!
# Chute sliding certificates (JSON)

A `chute-slide` certificate claims that bulk material slides down a chute, with at least an
acceleration (`Englib.OtherEngineering.Chute`): `g (s − μ c)`, positive exactly when `μ c < s`.

```json
{ "kind": "chute-slide", "gravity": {...}, "sine": {...}, "cosine": {...}, "friction": {...},
  "minAccel": {...} }
```

Units: m/s²; sine, cosine and friction have none.

## Main definitions

* `Cert.ChuteSlideLit`, `Cert.VerifiedChuteSlide`, `Cert.verifyChuteSlideJson`.

## Main statements

* `Cert.VerifiedChuteSlide.slides` (in `Englib.Cert.OtherEngineering.ChuteSlide.Meaning`): **the
  material slides**.

## Tags

certificate, JSON, chute, bulk solids, wall friction
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ChuteSlideLit where
  /-- Must be `"chute-slide"`. -/
  kind : String
  /-- Gravity (m/s²). -/
  gravity : RatLit
  /-- Sine of the chute angle. -/
  sine : RatLit
  /-- Cosine of the chute angle. -/
  cosine : RatLit
  /-- Wall friction coefficient. -/
  friction : RatLit
  /-- Smallest acceleration claimed, positive (m/s²). -/
  minAccel : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive gravity and claim, and the acceleration at least the claim. -/
def ChuteSlideCheck (g s c mu a : Rat) : Prop :=
  0 < g ∧ 0 < a ∧ a ≤ Chute.accelQ g s c mu

instance (g s c mu a : Rat) : Decidable (ChuteSlideCheck g s c mu a) := by
  unfold ChuteSlideCheck; infer_instance

/-- A verified `chute-slide` certificate. -/
structure VerifiedChuteSlide where
  /-- Gravity (m/s²). -/
  g : Rat
  /-- Sine of the chute angle. -/
  s : Rat
  /-- Cosine of the chute angle. -/
  c : Rat
  /-- Wall friction coefficient. -/
  mu : Rat
  /-- Smallest acceleration claimed, positive (m/s²). -/
  a : Rat
  /-- **Proof** of the check. -/
  ok : ChuteSlideCheck g s c mu a
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("friction", mu)] [("sine", s), ("cosine", c)]

/-- Validate a raw `chute-slide` certificate. -/
def verifyChuteSlide (cert : ChuteSlideLit) : Except String VerifiedChuteSlide := do
  unless cert.kind = "chute-slide" do
    throw s!"kind: expected \"chute-slide\", got \"{cert.kind}\""
  checkVector "data" #[cert.gravity, cert.sine, cert.cosine, cert.friction, cert.minAccel] 5
  let g := cert.gravity.toRat
  let s := cert.sine.toRat
  let c := cert.cosine.toRat
  let mu := cert.friction.toRat
  let a := cert.minAccel.toRat
  let hs ← possible? [("friction", mu)] [("sine", s), ("cosine", c)]
  if hok : ChuteSlideCheck g s c mu a then
    pure ⟨g, s, c, mu, a, hok, hs.down⟩
  else
    unless decide (0 < g ∧ 0 < a) do throw "gravity, minAccel: must be positive"
    throw s!"acceleration: {showShort (Chute.accelQ g s c mu)} m/s², less than the {showShort a} \
      claimed. A steeper chute or a smoother liner helps"

/-- `verifyChuteSlide` of a certificate's JSON value. -/
def verifyChuteSlideOfJson (j : Json) : Except String VerifiedChuteSlide := do
  let cert ← fromJson? (α := ChuteSlideLit) j
  verifyChuteSlide cert

/-- Parse a JSON string and `verifyChuteSlide` it. -/
def verifyChuteSlideJson (s : String) : Except String VerifiedChuteSlide := do
  let j ← Json.parse s
  verifyChuteSlideOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringChuteSlide

open Englib.Run Englib.Cert

/-- Checks `chute-slide` certificates. -/
def checkChuteSlide : KindCheck := .json fun j => do
  let V ← verifyChuteSlideOfJson j
  pure ("slides",
    s!"  ({showShort (Chute.accelQ V.g V.s V.c V.mu)} m/s²; ",
    ["a sliding block with Coulomb friction: cohesion and internal friction change real flow",
      "the wall friction measured on this material and liner"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "chute-slide", check := checkChuteSlide }]

end Englib.Cert.Kinds.OtherEngineeringChuteSlide
