/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.Deposition.Defs

/-!
# Deposited film thickness certificates (JSON)

A `film-thickness` certificate claims that a film grown at a rate for a time has a thickness in a
range (`Englib.Nanotechnology.Deposition`): `g t`.

```json
{ "kind": "film-thickness", "rate": {...}, "time": {...}, "low": {...}, "high": {...} }
```

Units: nm/s, s, nm.

## Main definitions

* `Cert.FilmThicknessLit`, `Cert.VerifiedFilmThickness`, `Cert.verifyFilmThicknessJson`.

## Main statements

* `Cert.VerifiedFilmThickness.in_range`: **the film is in the range claimed**.

## Tags

certificate, JSON, thin film, deposition rate, nanofabrication
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FilmThicknessLit where
  /-- Must be `"film-thickness"`. -/
  kind : String
  /-- Growth rate (nm/s). -/
  rate : RatLit
  /-- Time (s). -/
  time : RatLit
  /-- Thinnest claimed (nm). -/
  low : RatLit
  /-- Thickest claimed (nm). -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the thickness in the range. -/
def FilmThicknessCheck (g t lo hi : Rat) : Prop :=
  lo ≤ Deposition.thicknessQ g t ∧ Deposition.thicknessQ g t ≤ hi

instance (g t lo hi : Rat) : Decidable (FilmThicknessCheck g t lo hi) := by
  unfold FilmThicknessCheck; infer_instance

/-- A verified `film-thickness` certificate. -/
structure VerifiedFilmThickness where
  /-- Growth rate (nm/s). -/
  g : Rat
  /-- Time (s). -/
  t : Rat
  /-- Thinnest claimed (nm). -/
  lo : Rat
  /-- Thickest claimed (nm). -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : FilmThicknessCheck g t lo hi

/-- **The film is in the range claimed.** -/
theorem VerifiedFilmThickness.in_range (V : VerifiedFilmThickness) :
    V.lo ≤ Deposition.thicknessQ V.g V.t ∧ Deposition.thicknessQ V.g V.t ≤ V.hi :=
  V.ok

/-- Validate a raw `film-thickness` certificate. -/
def verifyFilmThickness (cert : FilmThicknessLit) : Except String VerifiedFilmThickness := do
  unless cert.kind = "film-thickness" do
    throw s!"kind: expected \"film-thickness\", got \"{cert.kind}\""
  checkVector "data" #[cert.rate, cert.time, cert.low, cert.high] 4
  let g := cert.rate.toRat
  let t := cert.time.toRat
  let lo := cert.low.toRat
  let hi := cert.high.toRat
  if hok : FilmThicknessCheck g t lo hi then
    pure ⟨g, t, lo, hi, hok⟩
  else
    throw s!"thickness: {showShort (Deposition.thicknessQ g t)} nm, outside {showShort lo} to \
      {showShort hi} nm"

/-- `verifyFilmThickness` of a certificate's JSON value. -/
def verifyFilmThicknessOfJson (j : Json) : Except String VerifiedFilmThickness := do
  let cert ← fromJson? (α := FilmThicknessLit) j
  verifyFilmThickness cert

/-- Parse a JSON string and `verifyFilmThickness` it. -/
def verifyFilmThicknessJson (s : String) : Except String VerifiedFilmThickness := do
  let j ← Json.parse s
  verifyFilmThicknessOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyFilmThickness

open Englib.Run Englib.Cert

/-- Checks `film-thickness` certificates. -/
def checkFilmThickness : KindCheck := .json fun j => do
  let V ← verifyFilmThicknessOfJson j
  pure ("in-range",
    s!"  ({showShort (Deposition.thicknessQ V.g V.t)} nm; ",
    ["a constant rate: nucleation delay and drift are measured separately",
      "uniformity over the wafer is another check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "film-thickness", check := checkFilmThickness }]

end Englib.Cert.Kinds.NanotechnologyFilmThickness
