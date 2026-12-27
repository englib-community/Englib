/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Shoelace.Defs
public import Englib.Core.Structure.PolygonSection.Defs

/-!
# Parcel area certificates (JSON)

A `parcel-area` certificate claims the exact area of a parcel of land from the coordinates of its
corners (shoelace formula).

```json
{ "kind": "parcel-area", "x": [], "y": [], "area": {} }
```

Units: m and m². The corners are given in order around the parcel, on a flat map grid. The area on
the ground differs by the scale factor of the map projection.

## Main definitions

* `Cert.ParcelLit`, `Cert.VerifiedParcel`, `Cert.verifyParcelJson`.

## Main statements

* `Cert.VerifiedParcel.area_eq`: **the area is exactly half the shoelace sum**, wherever the
  origin of the grid is.
* `Cert.VerifiedParcel.uncrossed`: no two sides cross each other, for a parcel with at most
  `Cert.crossingMax` corners (in a figure of eight, the two loops would be subtracted).

## Tags

certificate, JSON, land survey, parcel, area, shoelace
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ParcelLit where
  /-- Must be `"parcel-area"`. -/
  kind : String
  /-- Easting of each corner (m). -/
  x : Array RatLit
  /-- Northing of each corner (m). -/
  y : Array RatLit
  /-- Area claimed (m²). -/
  area : RatLit
  deriving FromJson, ToJson, Repr

/-- The sides of a parcel are compared two by two for crossings up to this many corners; the time
grows with the square of their number. A choice of this library: larger parcels are accepted, and
the verdict says that crossings were not looked for. -/
def crossingMax : Nat := 300

/-- **Side `i` and side `j` of the parcel cross**: the two ends of each lie on strictly opposite
sides of the other. Sides that only touch do not count: a corner given twice, or a cut to a hole
and back, leaves the shoelace sum right. Side `i` goes from corner `i` to the next one. -/
def SidesCross {n : Nat} (x y : Fin n → Rat) (i j : Fin n) : Prop :=
  let a := (x i, y i)
  let b := (x (Shoelace.nextQ i), y (Shoelace.nextQ i))
  let c := (x j, y j)
  let d := (x (Shoelace.nextQ j), y (Shoelace.nextQ j))
  PolygonSection.orient a b c * PolygonSection.orient a b d < 0 ∧
    PolygonSection.orient c d a * PolygonSection.orient c d b < 0

instance {n : Nat} (x y : Fin n → Rat) (i j : Fin n) : Decidable (SidesCross x y i j) := by
  unfold SidesCross; infer_instance

/-- A verified parcel certificate. -/
structure VerifiedParcel where
  /-- Number of corners. -/
  n : Nat
  /-- Eastings. -/
  x : Fin n → Rat
  /-- Northings. -/
  y : Fin n → Rat
  /-- Area. -/
  A : Rat
  /-- **Proof** of the check. -/
  ok : 3 ≤ n ∧ (Shoelace.twiceAreaQ x y).abs / 2 = A
  /-- **Proof** that no two sides cross, for at most `crossingMax` corners. -/
  uncrossed : n ≤ crossingMax → ∀ i j : Fin n, i < j → ¬ SidesCross x y i j

/-- Validate a raw `parcel-area` certificate. -/
def verifyParcel (c : ParcelLit) : Except String VerifiedParcel := do
  unless c.kind = "parcel-area" do throw s!"kind: expected \"parcel-area\", got \"{c.kind}\""
  let n := c.x.size
  checkVector "x" c.x n
  checkVector "y" c.y n
  checkVector "area" #[c.area] 1
  let x : Fin n → Rat := fun i => vecEntry c.x i
  let y : Fin n → Rat := fun i => vecEntry c.y i
  let A := c.area.toRat
  if h : 3 ≤ n ∧ (Shoelace.twiceAreaQ x y).abs / 2 = A then
    if hc : n ≤ crossingMax → ∀ i j : Fin n, i < j → ¬ SidesCross x y i j then
      pure ⟨n, x, y, A, h, hc⟩
    else
      for i in List.finRange n do
        for j in List.finRange n do
          if i < j ∧ SidesCross x y i j then
            throw s!"side {i.val} (from corner {i.val}) and side {j.val} cross each other: the \
              corners are not in order around the parcel, so the formula does not give its area"
      throw "two sides cross each other"
  else
    unless 3 ≤ n do throw "x, y: a parcel needs at least three corners"
    throw s!"the area is {(Shoelace.twiceAreaQ x y).abs / 2} m² (about \
      {showDec ((Shoelace.twiceAreaQ x y).abs / 2) 2}), not {A}"

/-- `verifyParcel` of a certificate's JSON value. -/
def verifyParcelOfJson (j : Json) : Except String VerifiedParcel := do
  let c ← fromJson? (α := ParcelLit) j
  verifyParcel c

/-- Parse a JSON string and `verifyParcel` it. -/
def verifyParcelJson (s : String) : Except String VerifiedParcel := do
  let j ← Json.parse s
  verifyParcelOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticShoelace

open Englib.Run Englib.Cert

/-- Checks `parcel-area` certificates. -/
def checkParcelArea : KindCheck := .json fun j => do
  let V ← verifyParcelOfJson j
  pure ("area-exact",
    s!"  ({V.n} corners, {V.A} m²; ",
    ["surveyed coordinates"] ++ if V.n ≤ crossingMax then [] else
      [s!"sides that do not cross (not checked for more than {crossingMax} corners)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "parcel-area", check := checkParcelArea }]

end Englib.Cert.Kinds.GeomaticShoelace
