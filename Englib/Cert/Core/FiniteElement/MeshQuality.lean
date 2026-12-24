/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.FiniteElement.Quality.Defs
public import Englib.Core.Elementary.CosPi.Defs
public import Englib.Core.Elementary.Exp.Defs

/-!
# Certificates: the quality of a mesh (JSON)

A `mesh-quality` certificate claims that every element of a mesh is not inverted, and
optionally bounds its angles and edge lengths:

```json
{ "kind": "mesh-quality", "shape": "triangle",
  "nodes": [[0, 0], [1, 0], [0, 1], ...], "elements": [[0, 1, 2], ...],
  "minAngle": "20", "maxAngle": "120", "maxEdge": "1/4" }
```

The shapes are `"triangle"` and `"quadrilateral"` (corners counterclockwise, points `[x, y]`)
and `"tetrahedron"` (corners `0, 1, 2` counterclockwise seen from corner 3, points
`[x, y, z]`). Angles are in degrees, strictly between 0 and 180; for a tetrahedron they are the
dihedral angles at its edges. The checker tests each element exactly
(`MeshQuality.elemOk`): its Jacobian determinants are positive (at the four corners for a
quadrilateral), the cosine of each angle is at most a lower bound of `cos minAngle` and at least
an upper bound of `cos maxAngle`, and the square of each edge is at most `maxEdge²`.

## Main definitions

* `Cert.MeshLit`, `Cert.VerifiedMesh`, `Cert.verifyMeshJson`.

## Main statements

* `Cert.VerifiedMesh.jac_pos`, `Cert.VerifiedMesh.quad_pos`, `Cert.VerifiedMesh.angle_ge`,
  `Cert.VerifiedMesh.angle_le`, `Cert.VerifiedMesh.edge_le` (in
  `Englib.Cert.Core.FiniteElement.MeshQuality.Meaning`).

## Tags

certificate, JSON, finite element, mesh quality, Jacobian, angle
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.MeshQuality

/-- Raw (untrusted) `mesh-quality` certificate. -/
structure MeshLit where
  /-- Must be `"mesh-quality"`. -/
  kind : String
  /-- `"triangle"`, `"quadrilateral"` or `"tetrahedron"`. -/
  shape : String
  /-- The points, `[x, y]` or `[x, y, z]`. -/
  nodes : Array (Array RatLit)
  /-- The corners of each element, as indices into `nodes`. -/
  elements : Array (Array Nat)
  /-- Claimed smallest angle, in degrees. -/
  minAngle : Option RatLit := none
  /-- Claimed largest angle, in degrees. -/
  maxAngle : Option RatLit := none
  /-- Claimed longest edge. -/
  maxEdge : Option RatLit := none
  /-- Name of the mesh (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- The claims, from the angles in degrees and the longest edge: the cosine of the smallest
angle bounded below and that of the largest bounded above (`TrigBounds.cosPiLoQ`,
`TrigBounds.cosPiHiQ`, rounded outward to 15 decimals so that the tests stay fast), the edge
squared. -/
def meshClaims (minA maxA hmax : Option Rat) : Claims :=
  ⟨minA.map fun a => ExpBounds.roundDown (TrigBounds.cosPiLoQ (a / 180)),
    maxA.map fun b => ExpBounds.roundUp (TrigBounds.cosPiHiQ (b / 180)),
    hmax.map fun h => h * h⟩

/-- A verified `mesh-quality` certificate. -/
structure VerifiedMesh where
  /-- The shape of the elements. -/
  shape : Shape
  /-- The points. -/
  nodes : Array (List Rat)
  /-- The elements. -/
  elements : List (List Nat)
  /-- Claimed smallest angle, in degrees. -/
  minA : Option Rat
  /-- Claimed largest angle, in degrees. -/
  maxA : Option Rat
  /-- Claimed longest edge. -/
  hmax : Option Rat
  /-- The claimed longest edge is positive. -/
  hpos : ∀ h ∈ hmax, 0 < h
  /-- **Proof** of the check. -/
  ok : meshOk shape (meshClaims minA maxA hmax) nodes elements = true

/-- A rational as a floating-point number, for messages only. -/
def ratToFloat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- The angle between two integer vectors in degrees, in floating point, for messages only. -/
def angleDeg (u v : List Int) : Float :=
  let c := Float.ofInt (vdot u v) /
    Float.sqrt (Float.ofInt (vdot u u) * Float.ofInt (vdot v v))
  Float.acos (max (-1) (min 1 c)) * 180 / 3.141592653589793

/-- Say why an element fails. -/
def elemWhy (s : Shape) (C : Claims) (minA maxA : Option Rat) (k : Nat) (P : List (List Rat)) :
    Except String Unit := do
  let D := denOf P
  let Q := scaleInt D P
  unless (jacs s P).all (0 < ·) do
    throw s!"elements[{k}]: a Jacobian determinant is {showShort ((jacs s P).foldl min 0)} \
      (zero or negative: the element is inverted, flat, or its corners are in the wrong order)"
  if let (some c, some a) := (C.minCos, minA) then
    for p in anglePairs s Q do
      unless cosLe p.1 p.2 c do
        throw s!"elements[{k}]: an angle of about {angleDeg p.1 p.2}°, below the claimed \
          {showShort a}°"
  if let (some c, some b) := (C.maxCos, maxA) then
    for p in anglePairs s Q do
      unless cosGe p.1 p.2 c do
        throw s!"elements[{k}]: an angle of about {angleDeg p.1 p.2}°, above the claimed \
          {showShort b}°"
  if let some h := C.maxEdge2 then
    for e in edgeVecs s P do
      unless decide (vdot e e ≤ h) do
        throw s!"elements[{k}]: an edge of length about {Float.sqrt (ratToFloat (vdot e e))}, \
          above the claimed {Float.sqrt (ratToFloat h)}"

/-- Read an optional positive angle below 180 degrees. -/
def readAngle (name : String) : Option RatLit → Except String (Option Rat)
  | none => pure none
  | some r => do
    let a := r.toRat
    unless decide (0 < a) && decide (a < 180) do
      throw s!"{name}: an angle in degrees strictly between 0 and 180, got {showShort a}"
    pure (some a)

/-- Validate a raw `mesh-quality` certificate. -/
def verifyMesh (c : MeshLit) : Except String VerifiedMesh := do
  unless c.kind = "mesh-quality" do
    throw s!"kind: expected \"mesh-quality\", got \"{c.kind}\""
  let s ← match c.shape with
    | "triangle" => pure Shape.tri
    | "quadrilateral" => pure Shape.quad
    | "tetrahedron" => pure Shape.tet
    | t => throw s!"shape: \"triangle\", \"quadrilateral\" or \"tetrahedron\", got \"{t}\""
  unless 0 < c.elements.size do throw "elements: at least one element"
  let mut N : Array (List Rat) := Array.mkEmpty c.nodes.size
  for p in c.nodes, i in [0:c.nodes.size] do
    unless p.size = s.dim do throw s!"nodes[{i}]: {s.dim} coordinates expected"
    checkVector s!"nodes[{i}]" p s.dim
    N := N.push (p.toList.map RatLit.toRat)
  for e in c.elements, k in [0:c.elements.size] do
    unless e.size = s.corners do throw s!"elements[{k}]: {s.corners} corners expected"
    for i in e do
      unless i < N.size do throw s!"elements[{k}]: node {i} does not exist ({N.size} nodes)"
  let minA ← readAngle "minAngle" c.minAngle
  let maxA ← readAngle "maxAngle" c.maxAngle
  let hmax := c.maxEdge.map RatLit.toRat
  let hpos : Bool := match hmax with
    | none => true
    | some h => decide (0 < h)
  unless hpos do throw "maxEdge: a positive length expected"
  let E := c.elements.toList.map Array.toList
  let C := meshClaims minA maxA hmax
  if hok : meshOk s C N E = true then
    if hp : ∀ h ∈ hmax, 0 < h then
      pure ⟨s, N, E, minA, maxA, hmax, hp, hok⟩
    else throw "maxEdge: a positive length expected"
  else
    for e in E, k in [0:E.length] do
      elemWhy s C minA maxA k (corners N e)
    throw "internal: mesh"

/-- `verifyMesh` of a certificate's JSON value. -/
def verifyMeshOfJson (j : Json) : Except String VerifiedMesh := do
  let cert ← fromJson? (α := MeshLit) j
  verifyMesh cert

/-- Parse a JSON string and `verifyMesh` it. -/
def verifyMeshJson (s : String) : Except String VerifiedMesh := do
  let j ← Json.parse s
  verifyMeshOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreFiniteElementMeshQuality

open Englib.Run Englib.Cert

/-- Checks `mesh-quality` certificates. -/
def checkMesh : KindCheck := .json fun j => do
  let V ← verifyMeshOfJson j
  let shape := match V.shape with
    | .tri => "triangles" | .quad => "quadrilaterals" | .tet => "tetrahedra"
  let what := ["positive Jacobians"] ++
    (V.minA.toList.map fun a => s!"angles ≥ {showShort a}°") ++
    (V.maxA.toList.map fun b => s!"angles ≤ {showShort b}°") ++
    (V.hmax.toList.map fun h => s!"edges ≤ {showShort h}")
  pure ("mesh checked",
    s!"  ({V.elements.length} {shape}, {V.nodes.size} nodes; {", ".intercalate what}; ",
    ["the mesh covers the intended region without overlap (not checked by this kind)",
      "the mesh is fine enough for the accuracy needed (an error estimate checks that)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mesh-quality", check := checkMesh }]

end Englib.Cert.Kinds.CoreFiniteElementMeshQuality
