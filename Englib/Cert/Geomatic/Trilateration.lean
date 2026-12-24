/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Position.Defs

/-!
# Trilateration certificates (JSON)

A `trilateration` certificate claims that a point is fixed by its distances to three known stations
that are not in line: the point given has exactly the squared distances given, and no other point of
the plane has them (`Englib.Geomatic.Position`).

```json
{ "kind": "trilateration", "aEast": {...}, "aNorth": {...}, "bEast": {...}, "bNorth": {...},
  "cEast": {...}, "cNorth": {...}, "dA": {...}, "dB": {...}, "dC": {...}, "x": {...}, "y": {...} }
```

Units: one length unit for the coordinates; its square for the squared distances.

## Main definitions

* `Cert.TrilaterationLit`, `Cert.VerifiedTrilateration`, `Cert.verifyTrilaterationJson`.

## Main statements

* `Cert.VerifiedTrilateration.unique` (in `Englib.Cert.Geomatic.Trilateration.Meaning`): **the point
  is the only one at these distances**.

## Tags

certificate, JSON, trilateration, position fixing
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TrilaterationLit where
  /-- Must be `"trilateration"`. -/
  kind : String
  /-- East coordinate of station A. -/
  aEast : RatLit
  /-- North coordinate of station A. -/
  aNorth : RatLit
  /-- East coordinate of station B. -/
  bEast : RatLit
  /-- North coordinate of station B. -/
  bNorth : RatLit
  /-- East coordinate of station C. -/
  cEast : RatLit
  /-- North coordinate of station C. -/
  cNorth : RatLit
  /-- Squared distance to A. -/
  dA : RatLit
  /-- Squared distance to B. -/
  dB : RatLit
  /-- Squared distance to C. -/
  dC : RatLit
  /-- East coordinate of the point. -/
  x : RatLit
  /-- North coordinate of the point. -/
  y : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: stations not in line and the point at the three squared distances. -/
def TrilaterationCheck (ax ay bx by_ cx cy dA dB dC x y : Rat) : Prop :=
  (bx - ax) * (cy - ay) - (cx - ax) * (by_ - ay) ≠ 0 ∧ Position.distSqQ x y ax ay = dA ∧
    Position.distSqQ x y bx by_ = dB ∧ Position.distSqQ x y cx cy = dC

instance (ax ay bx by_ cx cy dA dB dC x y : Rat) :
    Decidable (TrilaterationCheck ax ay bx by_ cx cy dA dB dC x y) := by
  unfold TrilaterationCheck; infer_instance

/-- A verified `trilateration` certificate. -/
structure VerifiedTrilateration where
  /-- East coordinate of station A. -/
  ax : Rat
  /-- North coordinate of station A. -/
  ay : Rat
  /-- East coordinate of station B. -/
  bx : Rat
  /-- North coordinate of station B. -/
  by_ : Rat
  /-- East coordinate of station C. -/
  cx : Rat
  /-- North coordinate of station C. -/
  cy : Rat
  /-- Squared distance to A. -/
  dA : Rat
  /-- Squared distance to B. -/
  dB : Rat
  /-- Squared distance to C. -/
  dC : Rat
  /-- East coordinate of the point. -/
  x : Rat
  /-- North coordinate of the point. -/
  y : Rat
  /-- **Proof** of the check. -/
  ok : TrilaterationCheck ax ay bx by_ cx cy dA dB dC x y

/-- Validate a raw `trilateration` certificate. -/
def verifyTrilateration (c : TrilaterationLit) : Except String VerifiedTrilateration := do
  unless c.kind = "trilateration" do
    throw s!"kind: expected \"trilateration\", got \"{c.kind}\""
  checkVector "data" #[c.aEast, c.aNorth, c.bEast, c.bNorth, c.cEast, c.cNorth, c.dA, c.dB, c.dC,
    c.x, c.y] 11
  let ax := c.aEast.toRat
  let ay := c.aNorth.toRat
  let bx := c.bEast.toRat
  let by_ := c.bNorth.toRat
  let cx := c.cEast.toRat
  let cy := c.cNorth.toRat
  let dA := c.dA.toRat
  let dB := c.dB.toRat
  let dC := c.dC.toRat
  let x := c.x.toRat
  let y := c.y.toRat
  if h : TrilaterationCheck ax ay bx by_ cx cy dA dB dC x y then
    pure ⟨ax, ay, bx, by_, cx, cy, dA, dB, dC, x, y, h⟩
  else
    unless decide ((bx - ax) * (cy - ay) - (cx - ax) * (by_ - ay) ≠ 0) do
      throw "stations: A, B and C are in line, so they do not fix a point"
    throw s!"distances: the point is at {showShort (Position.distSqQ x y ax ay)}, \
      {showShort (Position.distSqQ x y bx by_)} and {showShort (Position.distSqQ x y cx cy)} \
      (squared) from A, B and C, not {showShort dA}, {showShort dB} and {showShort dC}"

/-- `verifyTrilateration` of a certificate's JSON value. -/
def verifyTrilaterationOfJson (j : Json) : Except String VerifiedTrilateration := do
  let c ← fromJson? (α := TrilaterationLit) j
  verifyTrilateration c

/-- Parse a JSON string and `verifyTrilateration` it. -/
def verifyTrilaterationJson (s : String) : Except String VerifiedTrilateration := do
  let j ← Json.parse s
  verifyTrilaterationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticTrilateration

open Englib.Run Englib.Cert

/-- Checks `trilateration` certificates. -/
def checkTrilateration : KindCheck := .json fun j => do
  let V ← verifyTrilaterationOfJson j
  pure ("fixed",
    s!"  (point {showShort V.x}, {showShort V.y}; ",
    ["exact distances in a plane: with measurement errors, use a least-squares fit",
      "horizontal distances: reduce slope distances first"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "trilateration", check := checkTrilateration }]

end Englib.Cert.Kinds.GeomaticTrilateration
