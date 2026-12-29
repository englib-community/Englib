/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Cert.Manufacturing.CncProgram
public import Englib.Manufacturing.Mold.Defs

/-!
# Moulded part certificates (JSON)

A `mold-part` certificate claims that the surface of a part, as a triangle mesh, can be made in a
two-part mould that opens along a given direction: the mesh is a closed oriented surface, the plane
of parting divides it, every face of the upper half faces up and every face of the lower half faces
down, and every face is drafted by at least the stated angle.

```json
{ "kind": "mold-part", "unit": "mm",
  "mesh": { "vertices": [[0, 0, 0], [10, 0, 0], ...], "triangles": [[0, 2, 1], ...] },
  "pull": [0, 0, 1], "partingPoint": [0, 0, 5], "minDraftSine": 0.0175 }
```

Lengths in millimetres (at most three decimals); `pull` is a vector of whole numbers; the triangles
are listed counter-clockwise as seen from outside; `minDraftSine` is the least sine of the angle
between a face and the pull direction (the sine of 1° is 0.01745: write a number at or above the
sine of the angle that is wanted).

## Main definitions

* `Cert.MoldPartLit`, `Cert.VerifiedMoldPart`, `Cert.verifyMoldPartJson`.

## Main statements

* `Cert.VerifiedMoldPart.safe` (in `Englib.Cert.Manufacturing.MoldPart.Meaning`).

## Tags

certificate, JSON, injection moulding, draft angle, undercut, mesh
-/

@[expose] public section

open Englib.Run Englib.Manufacturing.Mold

namespace Englib.Cert

/-- The surface of the part (raw). -/
structure MoldMeshLit where
  /-- The vertices, in millimetres. -/
  vertices : Array (Array RatLit)
  /-- The triangles: three indices of vertices, counter-clockwise as seen from outside. -/
  triangles : Array (Array Nat)
  deriving FromJson, ToJson

/-- A raw `mold-part` certificate. -/
structure MoldPartLit where
  /-- Must be `"mold-part"`. -/
  kind : String
  /-- Must be `"mm"`. -/
  unit : String
  /-- The mesh. -/
  mesh : MoldMeshLit
  /-- The direction in which the upper half of the mould is pulled (whole numbers). -/
  pull : Array RatLit
  /-- A point of the plane of parting, in millimetres. -/
  partingPoint : Array RatLit
  /-- The least sine of the angle between a face and the pull direction. -/
  minDraftSine : RatLit
  deriving FromJson, ToJson

/-- A verified `mold-part` certificate. -/
structure VerifiedMoldPart where
  /-- The mesh. -/
  mesh : Mesh
  /-- The mould. -/
  M : Mould
  /-- **Proof**: the mesh is a closed oriented surface, and every face is in order. -/
  ok : checkMould M mesh = true
  /-- The report. -/
  text : String

/-- A whole number, possibly negative. -/
def moldInt (what : String) (r : RatLit) : Except String Int :=
  let q := r.toRat
  if q.den = 1 then .ok q.num else .error s!"{what}: expected whole numbers"

/-- Validate a raw `mold-part` certificate. -/
def verifyMoldPart (c : MoldPartLit) : Except String VerifiedMoldPart := do
  unless c.kind = "mold-part" do throw s!"kind: expected \"mold-part\", got \"{c.kind}\""
  unless c.unit = "mm" do throw "unit: only \"mm\" is read"
  let mut verts : Array V3 := #[]
  for v in c.mesh.vertices do
    let p ← cncPoint "vertex" v
    verts := verts.push ⟨p.x, p.y, p.z⟩
  let mut tris : Array (Nat × Nat × Nat) := #[]
  for t in c.mesh.triangles do
    unless t.size == 3 do throw "a triangle has three vertices"
    tris := tris.push (t[0]!, t[1]!, t[2]!)
  unless c.pull.size == 3 do throw "pull: expected three numbers"
  let pull : V3 := ⟨← moldInt "pull" c.pull[0]!, ← moldInt "pull" c.pull[1]!,
    ← moldInt "pull" c.pull[2]!⟩
  let pp ← cncPoint "partingPoint" c.partingPoint
  let s := c.minDraftSine.toRat
  unless 0 ≤ s && s ≤ 1 do throw "minDraftSine: expected a number from 0 to 1"
  let M : Mould := ⟨pull, ⟨pp.x, pp.y, pp.z⟩, s.num.toNat, s.den⟩
  let mesh : Mesh := ⟨verts, tris⟩
  if h : checkMould M mesh = true then
    let vol := mesh.six * 100 / 6000000000
    let cents := (vol % 100).toNat
    pure ⟨mesh, M, h, s!"{tris.size} triangles enclose {vol / 100}.{if cents < 10 then "0" else ""}\
      {cents} mm³; every face is on the right side of the parting plane, faces the way its half \
      of the mould opens and is drafted by at least the sine {s.num}/{s.den}"⟩
  else throw ((diagnoseMould M mesh).getD "the check failed (a problem in the checker: please \
    report)")

/-- `verifyMoldPart` of a certificate's JSON value. -/
def verifyMoldPartOfJson (j : Json) : Except String VerifiedMoldPart := do
  let c ← fromJson? (α := MoldPartLit) j
  verifyMoldPart c

/-- Parse a JSON string and `verifyMoldPart` it. -/
def verifyMoldPartJson (s : String) : Except String VerifiedMoldPart := do
  let j ← Json.parse s
  verifyMoldPartOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingMoldPart

open Englib.Run Englib.Cert

/-- Checks `mold-part` certificates. -/
def checkMoldPart : KindCheck := .json fun j => do
  let V ← verifyMoldPartOfJson j
  pure ("demoldable", s!"  ({V.text}; ",
    ["the mesh is the surface of the part, and it does not cross itself (not checked)",
     "the mould opens along the pull direction and the parting is the plane stated",
     "nothing is said about the wall thickness, the gate, the cooling or the shrinkage"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mold-part", check := checkMoldPart }]

end Englib.Cert.Kinds.ManufacturingMoldPart
