/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.Scherrer.Defs

/-!
# Crystallite size certificates (JSON)

A `crystal-size` certificate claims that the crystallites of a powder or a film are at most a given
size, from the width of an X-ray peak, and so is any sample with a broader peak
(`Englib.Nanotechnology.Scherrer`): the size is `K λ / (β cos θ)`. The cosine of the angle is an
input.

```json
{ "kind": "crystal-size", "shapeFactor": {...}, "wavelength": {...}, "width": {...}, "cosTheta":
  {...}, "maxSize": {...} }
```

Units: nm for the wavelength and the size; radians for the width `β`.

## Main definitions

* `Cert.CrystalSizeLit`, `Cert.VerifiedCrystalSize`, `Cert.verifyCrystalSizeJson`.

## Main statements

* `Cert.VerifiedCrystalSize.size_le` (in `Englib.Cert.Nanotechnology.CrystalSize.Meaning`): **the
  crystallites are at most the size claimed**.

## Tags

certificate, JSON, Scherrer, X-ray diffraction, crystallite size
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CrystalSizeLit where
  /-- Must be `"crystal-size"`. -/
  kind : String
  /-- Shape factor `K` (about 0.9). -/
  shapeFactor : RatLit
  /-- X-ray wavelength. -/
  wavelength : RatLit
  /-- Peak width `β` (radians, instrument broadening removed). -/
  width : RatLit
  /-- Cosine of the Bragg angle. -/
  cosTheta : RatLit
  /-- Largest size claimed. -/
  maxSize : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive width and cosine, `0 ≤ K λ` and the size at most the claim. -/
def CrystalSizeCheck (k w beta ct Lmax : Rat) : Prop :=
  0 ≤ k * w ∧ 0 < beta ∧ 0 < ct ∧ Scherrer.sizeQ k w beta ct ≤ Lmax

instance (k w beta ct Lmax : Rat) : Decidable (CrystalSizeCheck k w beta ct Lmax) := by
  unfold CrystalSizeCheck; infer_instance

/-- A verified `crystal-size` certificate. -/
structure VerifiedCrystalSize where
  /-- Shape factor `K` (about 0.9). -/
  k : Rat
  /-- X-ray wavelength. -/
  w : Rat
  /-- Peak width `β` (radians, instrument broadening removed). -/
  beta : Rat
  /-- Cosine of the Bragg angle. -/
  ct : Rat
  /-- Largest size claimed. -/
  Lmax : Rat
  /-- **Proof** of the check. -/
  ok : CrystalSizeCheck k w beta ct Lmax
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("cosTheta", ct)]

/-- Validate a raw `crystal-size` certificate. -/
def verifyCrystalSize (cert : CrystalSizeLit) : Except String VerifiedCrystalSize := do
  unless cert.kind = "crystal-size" do
    throw s!"kind: expected \"crystal-size\", got \"{cert.kind}\""
  checkVector "data" #[cert.shapeFactor, cert.wavelength, cert.width, cert.cosTheta, cert.maxSize] 5
  let k := cert.shapeFactor.toRat
  let w := cert.wavelength.toRat
  let beta := cert.width.toRat
  let ct := cert.cosTheta.toRat
  let Lmax := cert.maxSize.toRat
  let hs ← possible? [] [("cosTheta", ct)]
  if hok : CrystalSizeCheck k w beta ct Lmax then
    pure ⟨k, w, beta, ct, Lmax, hok, hs.down⟩
  else
    unless decide (0 ≤ k * w) do throw "shapeFactor, wavelength: K λ must not be negative"
    unless decide (0 < beta ∧ 0 < ct) do throw "width, cosTheta: must be positive"
    let got := Scherrer.sizeQ k w beta ct
    throw s!"size: {showShort got}, above the {showShort Lmax} claimed{beyondText got Lmax}"

/-- `verifyCrystalSize` of a certificate's JSON value. -/
def verifyCrystalSizeOfJson (j : Json) : Except String VerifiedCrystalSize := do
  let cert ← fromJson? (α := CrystalSizeLit) j
  verifyCrystalSize cert

/-- Parse a JSON string and `verifyCrystalSize` it. -/
def verifyCrystalSizeJson (s : String) : Except String VerifiedCrystalSize := do
  let j ← Json.parse s
  verifyCrystalSizeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyCrystalSize

open Englib.Run Englib.Cert

/-- Checks `crystal-size` certificates. -/
def checkCrystalSize : KindCheck := .json fun j => do
  let V ← verifyCrystalSizeOfJson j
  pure ("size-ok",
    s!"  ({showShort (Scherrer.sizeQ V.k V.w V.beta V.ct)}; ",
    ["instrument broadening removed from the width; strain broadening not separated",
      "Scherrer gives a mean size of coherent domains, valid below about 100 nm"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "crystal-size", check := checkCrystalSize }]

end Englib.Cert.Kinds.NanotechnologyCrystalSize
