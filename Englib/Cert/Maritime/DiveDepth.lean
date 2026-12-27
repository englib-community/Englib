/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.DiveDepth.Defs

/-!
# Diving depth certificates (JSON)

A `dive-depth` certificate claims that a pressure hull at a depth carries at most an allowable
outside pressure, and so at any shallower depth (`Englib.Maritime.DiveDepth`): `ρ g d`.

```json
{ "kind": "dive-depth", "density": {...}, "gravity": {...}, "depth": {...}, "allowable": {...} }
```

Units: kg/m³, m/s², m, Pa.

## Main definitions

* `Cert.DiveDepthLit`, `Cert.VerifiedDiveDepth`, `Cert.verifyDiveDepthJson`.

## Main statements

* `Cert.VerifiedDiveDepth.within` (in `Englib.Cert.Maritime.DiveDepth.Meaning`): **the hull carries
  at most its allowable pressure**.

## Tags

certificate, JSON, submersible, pressure hull, diving depth
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DiveDepthLit where
  /-- Must be `"dive-depth"`. -/
  kind : String
  /-- Water density (kg/m³). -/
  density : RatLit
  /-- Gravity (m/s²). -/
  gravity : RatLit
  /-- Depth (m). -/
  depth : RatLit
  /-- Allowable outside pressure (Pa). -/
  allowable : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `ρ g ≥ 0` and the pressure at most the allowable. -/
def DiveDepthCheck (rho g d p : Rat) : Prop :=
  0 ≤ rho * g ∧ DiveDepth.pressureQ rho g d ≤ p

instance (rho g d p : Rat) : Decidable (DiveDepthCheck rho g d p) := by
  unfold DiveDepthCheck; infer_instance

/-- A verified `dive-depth` certificate. -/
structure VerifiedDiveDepth where
  /-- Water density (kg/m³). -/
  rho : Rat
  /-- Gravity (m/s²). -/
  g : Rat
  /-- Depth (m). -/
  d : Rat
  /-- Allowable outside pressure (Pa). -/
  p : Rat
  /-- **Proof** of the check. -/
  ok : DiveDepthCheck rho g d p
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("depth", d)]

/-- Validate a raw `dive-depth` certificate. -/
def verifyDiveDepth (cert : DiveDepthLit) : Except String VerifiedDiveDepth := do
  unless cert.kind = "dive-depth" do
    throw s!"kind: expected \"dive-depth\", got \"{cert.kind}\""
  checkVector "data" #[cert.density, cert.gravity, cert.depth, cert.allowable] 4
  let rho := cert.density.toRat
  let g := cert.gravity.toRat
  let d := cert.depth.toRat
  let p := cert.allowable.toRat
  let hs ← possible? [("depth", d)]
  if hok : DiveDepthCheck rho g d p then
    pure ⟨rho, g, d, p, hok, hs.down⟩
  else
    unless decide (0 ≤ rho * g) do throw "density, gravity: must not be negative"
    throw s!"pressure: {showShort (DiveDepth.pressureQ rho g d)} Pa, above the allowable \
      {showShort p} Pa. Limit the depth to {showShort (p / (rho * g))} m"

/-- `verifyDiveDepth` of a certificate's JSON value. -/
def verifyDiveDepthOfJson (j : Json) : Except String VerifiedDiveDepth := do
  let cert ← fromJson? (α := DiveDepthLit) j
  verifyDiveDepth cert

/-- Parse a JSON string and `verifyDiveDepth` it. -/
def verifyDiveDepthJson (s : String) : Except String VerifiedDiveDepth := do
  let j ← Json.parse s
  verifyDiveDepthOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeDiveDepth

open Englib.Run Englib.Cert

/-- Checks `dive-depth` certificates. -/
def checkDiveDepth : KindCheck := .json fun j => do
  let V ← verifyDiveDepthOfJson j
  pure ("within",
    s!"  ({showShort (DiveDepth.pressureQ V.rho V.g V.d)} Pa; ",
    ["hydrostatic pressure above the surface pressure only",
      "the allowable pressure comes from the hull's design and the rules used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dive-depth", check := checkDiveDepth }]

end Englib.Cert.Kinds.MaritimeDiveDepth
