/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.Antenna.Defs

/-!
# Far-field distance certificates (JSON)

A `far-field` certificate claims that a measurement or a link point lies in the far field of an
antenna of size `D` at the wavelength `λ`, and so does every point farther away
(`Englib.Communications.Antenna`): the far field starts at the Fraunhofer distance `2 D² / λ`.

```json
{ "kind": "far-field", "size": {...}, "wavelength": {...}, "distance": {...} }
```

Units: m.

## Main definitions

* `Cert.FarFieldLit`, `Cert.VerifiedFarField`, `Cert.verifyFarFieldJson`.

## Main statements

* `Cert.VerifiedFarField.far` (in `Englib.Cert.Communications.FarField.Meaning`): **the point is in
  the far field**, and so is every point
  farther away.

## Tags

certificate, JSON, far field, Fraunhofer distance, antenna measurement
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FarFieldLit where
  /-- Must be `"far-field"`. -/
  kind : String
  /-- Largest dimension of the antenna (m). -/
  size : RatLit
  /-- Wavelength (m). -/
  wavelength : RatLit
  /-- Distance to the antenna (m). -/
  distance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive wavelength and `2 D² / λ ≤ r`. -/
def FarFieldCheck (D w r : Rat) : Prop :=
  0 < w ∧ Antenna.farFieldQ D w ≤ r

instance (D w r : Rat) : Decidable (FarFieldCheck D w r) := by
  unfold FarFieldCheck; infer_instance

/-- A verified `far-field` certificate. -/
structure VerifiedFarField where
  /-- Largest dimension of the antenna (m). -/
  D : Rat
  /-- Wavelength (m). -/
  w : Rat
  /-- Distance to the antenna (m). -/
  r : Rat
  /-- **Proof** of the check. -/
  ok : FarFieldCheck D w r

/-- Validate a raw `far-field` certificate. -/
def verifyFarField (c : FarFieldLit) : Except String VerifiedFarField := do
  unless c.kind = "far-field" do
    throw s!"kind: expected \"far-field\", got \"{c.kind}\""
  checkVector "data" #[c.size, c.wavelength, c.distance] 3
  let D := c.size.toRat
  let w := c.wavelength.toRat
  let r := c.distance.toRat
  if h : FarFieldCheck D w r then
    pure ⟨D, w, r, h⟩
  else
    unless decide (0 < w) do throw "wavelength: must be positive"
    throw s!"far field: starts at {showShort (Antenna.farFieldQ D w)} m, beyond the \
      {showShort r} m given"

/-- `verifyFarField` of a certificate's JSON value. -/
def verifyFarFieldOfJson (j : Json) : Except String VerifiedFarField := do
  let c ← fromJson? (α := FarFieldLit) j
  verifyFarField c

/-- Parse a JSON string and `verifyFarField` it. -/
def verifyFarFieldJson (s : String) : Except String VerifiedFarField := do
  let j ← Json.parse s
  verifyFarFieldOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsFarField

open Englib.Run Englib.Cert

/-- Checks `far-field` certificates. -/
def checkFarField : KindCheck := .json fun j => do
  let V ← verifyFarFieldOfJson j
  pure ("far-field",
    s!"  (from {showShort (Antenna.farFieldQ V.D V.w)} m on; ",
    ["the Fraunhofer criterion: a phase error of at most π/8 across the antenna",
      "antennas large against the wavelength; small ones need a few wavelengths too"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "far-field", check := checkFarField }]

end Englib.Cert.Kinds.CommunicationsFarField
