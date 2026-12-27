/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Pressure.ThinVessel.Defs

/-!
# Pressure vessel certificates (JSON)

A `vessel` certificate claims that the wall of a thin cylinder (a tank or a pipe) under inner
pressure is thick enough: both wall stresses stay below an allowable stress.

```json
{ "kind": "vessel", "pressure": {}, "radius": {}, "thickness": {}, "ratio": {},
  "allowable": {} }
```

Units: any consistent set, for example MPa, mm, mm and MPa. The thin-wall formulas hold only when
the radius is at least `ratio` thicknesses; the checker refuses thicker walls. The allowable
stress, with its safety factor, is the user's choice (it comes from the design code they follow).
Ends, nozzles, welds, corrosion and buckling under outer pressure are not checked.

## Main definitions

* `Cert.VesselLit`, `Cert.VerifiedVessel`, `Cert.verifyVesselJson`.

## Main statements

* `Cert.VerifiedVessel.stresses_le` (in `Englib.Cert.Mechanical.Pressure.ThinVessel.Meaning`): **the
  hoop and the axial stress are at most the allowable one**.

## Tags

certificate, JSON, pressure vessel, pipe, hoop stress
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure VesselLit where
  /-- Must be `"vessel"`. -/
  kind : String
  /-- Inner pressure. -/
  pressure : RatLit
  /-- Mean radius. -/
  radius : RatLit
  /-- Wall thickness. -/
  thickness : RatLit
  /-- The radius must be at least `ratio` thicknesses (range of the thin-wall theory). -/
  ratio : RatLit
  /-- Allowable stress. -/
  allowable : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified vessel certificate. -/
structure VerifiedVessel where
  /-- The vessel. -/
  v : Pressure.Vessel
  /-- Range of the theory. -/
  ratio : Rat
  /-- Allowable stress. -/
  allow : Rat
  /-- **Proof** of the check. -/
  ok : v.Check ratio allow
  /-- **Proof** that the certificate says from which ratio `r / t` a wall counts as thin. -/
  thin : 0 < ratio

/-- Validate a raw `vessel` certificate. -/
def verifyVessel (c : VesselLit) : Except String VerifiedVessel := do
  unless c.kind = "vessel" do throw s!"kind: expected \"vessel\", got \"{c.kind}\""
  checkVector "data" #[c.pressure, c.radius, c.thickness, c.ratio, c.allowable] 5
  let v : Pressure.Vessel := ⟨c.pressure.toRat, c.radius.toRat, c.thickness.toRat⟩
  let ratio := c.ratio.toRat
  let allow := c.allowable.toRat
  if h : v.Check ratio allow ∧ 0 < ratio then pure ⟨v, ratio, allow, h.1, h.2⟩
  else
    unless decide (0 < ratio) do
      throw "ratio: must be positive (the ratio r / t from which the wall counts as thin)"
    unless decide (0 < v.t) do throw "thickness: must be positive"
    unless decide (ratio * v.t ≤ v.r) do
      throw s!"the radius is {showDec (v.r / v.t) 1} thicknesses, fewer than {showDec ratio 1}: \
        the wall is too thick for the thin-wall formulas"
    unless decide (0 ≤ v.p ∧ 0 ≤ v.r) do throw "pressure, radius: must not be negative"
    throw s!"the hoop stress is {showDec v.hoop 2}, above the allowable {showDec allow 2}; the \
      thickness must be at least {showDecUp (v.p * v.r / allow) 2}"

/-- `verifyVessel` of a certificate's JSON value. -/
def verifyVesselOfJson (j : Json) : Except String VerifiedVessel := do
  let c ← fromJson? (α := VesselLit) j
  verifyVessel c

/-- Parse a JSON string and `verifyVessel` it. -/
def verifyVesselJson (s : String) : Except String VerifiedVessel := do
  let j ← Json.parse s
  verifyVesselOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalPressureThinVessel

open Englib.Run Englib.Cert

/-- Checks `vessel` certificates. -/
def checkVessel : KindCheck := .json fun j => do
  let V ← verifyVesselOfJson j
  pure ("within-allowable",
    s!"  (hoop stress {V.v.hoop}; ",
    ["allowable stress from the design code", "measured thickness"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "vessel", check := checkVessel }]

end Englib.Cert.Kinds.MechanicalPressureThinVessel
