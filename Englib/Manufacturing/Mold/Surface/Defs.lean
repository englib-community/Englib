/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Mold.Defs
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# A moulded part: the surface does not pinch, cross itself, or come too close to itself

Three more checks of a triangle mesh (`Englib.Manufacturing.Mold.Defs`), all with whole numbers:

* **No pinched vertex** (`Mesh.fansOk`): the triangles that meet at a vertex follow each other
  round it in one ring. (A vertex where two cones touch has two rings.)
* **No two triangles cross** (`Mesh.noCross`): two triangles that have no vertex in common do not
  meet. Triangles are put in a grid of cubes, and only the pairs that share a cube are compared,
  by *separating axes* (the 3 axes, the normals of the two triangles, the 9 products of an edge of
  each, and the 6 products of a normal and an edge): if the projections of the two triangles on one
  of these directions do not meet, the triangles do not meet. For triangles this finds a
  separating direction whenever they are apart.
* **No thin wall, as sampled** (`Mesh.wallOk`): from the centre of every triangle, the segment of
  length `t` that goes into the part along its normal meets no other triangle.

## What this means, and what it does not

Triangles that share a vertex are not compared: a fold at a vertex or along an edge is not seen by
`noCross` (the draft check of every face already forbids a fold between two faces that share an
edge, since both must face the same way). The wall check looks at one point of each triangle, its
centre: a thin wall that falls between the centres of its triangles is not seen, and a wall that is
thinner only near an edge is seen only if a centre is near enough. It is a sample, not a proof that
the wall is everywhere at least `t` thick. The segment is a little longer than `t` (by less than
`t / |n|`, for the vector `n` of the triangle, of length twice its area in µm²).

## Summary

- Contents: the checks of a triangle mesh for pinched vertices, crossing triangles and thin walls
- Results: **no vertex is pinched; no two triangles without a common vertex meet; from the centre
  of every triangle a segment of the stated length into the part meets no other triangle**, with
  whole numbers only

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Manufacturing.Mold

open Std

/-! ### Vertices that are not pinched -/

/-- The third corner of the triangle that has the directed edge `a → b`, for every directed edge
(each triangle has three, going round it). -/
def Mesh.thirds (m : Mesh) : HashMap (Nat × Nat) Nat :=
  m.tris.foldl (fun h (a, b, c) => ((h.insert (a, b) c).insert (b, c) a).insert (c, a) b) {}

/-- Remember the first end `w` of an edge that leaves `v`. -/
def setFirst (h : HashMap Nat Nat) (v w : Nat) : HashMap Nat Nat :=
  if h.contains v then h else h.insert v w

/-- One end of an edge that leaves each vertex: the first met. -/
def Mesh.firstOut (m : Mesh) : HashMap Nat Nat :=
  m.tris.foldl (fun h (a, b, c) => setFirst (setFirst (setFirst h a b) b c) c a) {}

/-- Go round the vertex `v` from the edge `v → cur`: the next triangle round `v` is the one that
has the edge `v → c`, where `c` is the third corner of the triangle that has `v → cur`. The edges
met are added to `vis`; the walk stops when it comes back to `b0`, or after `fuel` steps. -/
def fanWalk (th : HashMap (Nat × Nat) Nat) (v b0 : Nat) :
    Nat → Nat → HashSet (Nat × Nat) → HashSet (Nat × Nat)
  | 0, _, vis => vis
  | f + 1, cur, vis =>
    let vis := vis.insert (v, cur)
    match th[(v, cur)]? with
    | none => vis
    | some c => if c == b0 then vis else fanWalk th v b0 f c vis

/-- Walk round the vertex `v`, from the first edge met that leaves it, unless that edge was
visited already. -/
def fanVisit (th : HashMap (Nat × Nat) Nat) (fs : HashMap Nat Nat) (fuel : Nat)
    (vis : HashSet (Nat × Nat)) (v : Nat) : HashSet (Nat × Nat) :=
  match fs[v]? with
  | none => vis
  | some b0 => if vis.contains (v, b0) then vis else fanWalk th v b0 fuel b0 vis

/-- The edges that the walks round every vertex meet (one walk for each vertex). -/
def Mesh.fanEdges (m : Mesh) : HashSet (Nat × Nat) :=
  let th := m.thirds
  let fs := m.firstOut
  let fuel := 3 * m.tris.size + 1
  m.tris.foldl (fun vis (a, b, c) =>
    fanVisit th fs fuel (fanVisit th fs fuel (fanVisit th fs fuel vis a) b) c) {}

/-- **No vertex is pinched**: the walk round each vertex meets every edge that leaves it. (The
walk goes from triangle to triangle through the edges that leave the vertex; if it does not meet
an edge, that edge is in another ring.) -/
def Mesh.fansOk (m : Mesh) : Bool :=
  let vis := m.fanEdges
  m.tris.all fun (a, b, c) => vis.contains (a, b) && vis.contains (b, c) && vis.contains (c, a)

/-- The first vertex that is pinched, for the answer. -/
def Mesh.pinched? (m : Mesh) : Option Nat := Id.run do
  let vis := m.fanEdges
  for (a, b, c) in m.tris do
    for (v, w) in [(a, b), (b, c), (c, a)] do
      if !vis.contains (v, w) then return some v
  return none

/-! ### Boxes and a grid of cubes -/

/-- A box with sides along the axes, from its lowest to its highest corner, in micrometres. -/
structure Box where
  /-- The lowest corner. -/
  lo : V3
  /-- The highest corner. -/
  hi : V3
  deriving Inhabited

/-- The index of the cube of side `c` that holds the coordinate `x`. -/
def cellIdx (c : Nat) (x : Int) : Int := x / (c : Int)

/-- The indices of the cubes (of side `c`) that the box touches. -/
def Box.cells (c : Nat) (b : Box) : List (Int × Int × Int) :=
  let x0 := cellIdx c b.lo.x
  let y0 := cellIdx c b.lo.y
  let z0 := cellIdx c b.lo.z
  (List.range ((cellIdx c b.hi.x - x0).toNat + 1)).flatMap fun (i : Nat) =>
    (List.range ((cellIdx c b.hi.y - y0).toNat + 1)).flatMap fun (j : Nat) =>
      (List.range ((cellIdx c b.hi.z - z0).toNat + 1)).map fun (k : Nat) =>
        (x0 + (i : Int), y0 + (j : Int), z0 + (k : Int))

/-- How many cubes the box touches. -/
def Box.ncells (c : Nat) (b : Box) : Nat :=
  ((cellIdx c b.hi.x - cellIdx c b.lo.x).toNat + 1) *
    ((cellIdx c b.hi.y - cellIdx c b.lo.y).toNat + 1) *
    ((cellIdx c b.hi.z - cellIdx c b.lo.z).toNat + 1)

/-- The cube of the lowest corner of the part that two boxes have in common (if they meet, it is
in both lists of cubes): a pair of boxes is compared in this cube only. -/
def firstCell (c : Nat) (a b : Box) : Int × Int × Int :=
  (cellIdx c (max a.lo.x b.lo.x), cellIdx c (max a.lo.y b.lo.y), cellIdx c (max a.lo.z b.lo.z))

/-- The cubes of the boxes `B`: for each cube, the list of the boxes that touch it. The boxes
that touch more than `cap` cubes are left out. -/
def gridOf (c cap : Nat) (B : Array Box) : HashMap (Int × Int × Int) (List Nat) :=
  (List.range B.size).foldl (fun h j =>
    if B[j]!.ncells c ≤ cap then
      (B[j]!.cells c).foldl (fun h k => h.insert k (j :: h.getD k [])) h
    else h) {}

/-- **The test of every pair of boxes that meet**: `ok i j` is true for each box `A i` and `B j`
that meet. The boxes that touch few cubes (at most `cap`) are compared only with those that share
the cube of their common corner; the others, which are few, with every box. -/
def gridAll (c cap : Nat) (A B : Array Box) (ok : Nat → Nat → Bool) : Bool :=
  let H := gridOf c cap B
  (List.range A.size).all (fun i =>
    if A[i]!.ncells c ≤ cap then
      (A[i]!.cells c).all fun k =>
        (H.getD k []).all fun j => firstCell c A[i]! B[j]! != k || ok i j
    else (List.range B.size).all fun j => ok i j) &&
  (List.range B.size).all fun j =>
    B[j]!.ncells c ≤ cap || (List.range A.size).all fun i => ok i j

/-! ### Triangles that do not cross -/

/-- A triangle: its three corners. -/
abbrev Tri3 := V3 × V3 × V3

/-- The corners of the triangle `t` of the mesh. -/
def Mesh.tri3 (m : Mesh) (t : Nat × Nat × Nat) : Tri3 := (m.v t.1, m.v t.2.1, m.v t.2.2)

/-- The values of the scalar product with `a` on the three corners: the least and the greatest. -/
def Tri3.range (a : V3) (t : Tri3) : Int × Int :=
  let d0 := a.dot t.1
  let d1 := a.dot t.2.1
  let d2 := a.dot t.2.2
  (min d0 (min d1 d2), max d0 (max d1 d2))

/-- The direction `a` separates two triangles: the values of the scalar product with `a` on one
are all below the values on the other. Then the triangles do not meet. -/
def sepBy (a : V3) (p q : Tri3) : Bool :=
  let rp := p.range a
  let rq := q.range a
  rp.2 < rq.1 || rq.2 < rp.1

/-- The edges of a triangle, going round it. -/
def Tri3.edges (t : Tri3) : List V3 :=
  [t.2.1.sub t.1, t.2.2.sub t.2.1, t.1.sub t.2.2]

/-- The vector product of two sides: the normal, twice the area. -/
def Tri3.normal (t : Tri3) : V3 := (t.2.1.sub t.1).cross (t.2.2.sub t.1)

/-- The directions that are tried: the axes, the two normals, the products of an edge of each
triangle with an edge of the other, and of a normal with an edge of its own triangle (for
triangles in one plane). -/
def sepAxes (p q : Tri3) : List V3 :=
  [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, p.normal, q.normal] ++
    p.edges.flatMap (fun e => q.edges.map fun f => e.cross f) ++
    p.edges.map (fun e => p.normal.cross e) ++ q.edges.map (fun f => q.normal.cross f)

/-- Some direction separates the two triangles. -/
def apart (p q : Tri3) : Bool := (sepAxes p q).any fun a => sepBy a p q

/-- Two triangles have a corner in common. -/
def sharesVertex (t u : Nat × Nat × Nat) : Bool :=
  t.1 == u.1 || t.1 == u.2.1 || t.1 == u.2.2 || t.2.1 == u.1 || t.2.1 == u.2.1 ||
    t.2.1 == u.2.2 || t.2.2 == u.1 || t.2.2 == u.2.1 || t.2.2 == u.2.2

/-- The least box that holds the triangle. -/
def Tri3.box (t : Tri3) : Box :=
  ⟨⟨min t.1.x (min t.2.1.x t.2.2.x), min t.1.y (min t.2.1.y t.2.2.y),
      min t.1.z (min t.2.1.z t.2.2.z)⟩,
    ⟨max t.1.x (max t.2.1.x t.2.2.x), max t.1.y (max t.2.1.y t.2.2.y),
      max t.1.z (max t.2.1.z t.2.2.z)⟩⟩

/-- The boxes of the triangles of the mesh. -/
def Mesh.boxes (m : Mesh) : Array Box := m.tris.map fun t => (m.tri3 t).box

/-- A side for the cubes of the grid: the mean of the greatest sides of the boxes of the triangles
(at least 1). -/
def Mesh.cellSize (m : Mesh) : Nat :=
  let s := m.boxes.foldl (fun s b => s + max (b.hi.x - b.lo.x) (max (b.hi.y - b.lo.y)
    (b.hi.z - b.lo.z))) (0 : Int)
  max 1 (s / (max 1 m.tris.size : Nat)).toNat

/-- The most cubes that a triangle may touch before it is compared with all the others. -/
def gridCap : Nat := 512

/-- **No two triangles meet**, except those that have a corner in common: for every pair of
triangles in the same cube of the grid of side `c`, a direction separates them. -/
def Mesh.noCross (m : Mesh) (c : Nat) : Bool :=
  decide (0 < c) && gridAll c gridCap m.boxes m.boxes fun i j =>
    !decide (i < j) || sharesVertex m.tris[i]! m.tris[j]! || apart (m.tri3 m.tris[i]!)
      (m.tri3 m.tris[j]!)

/-- The first two triangles that meet (without a common corner), for the answer. -/
def Mesh.crossing? (m : Mesh) (c : Nat) : Option (Nat × Nat) := Id.run do
  let B := m.boxes
  let H := gridOf c gridCap B
  for i in [0:B.size] do
    for k in B[i]!.cells c do
      for j in H.getD k [] do
        if i < j && !sharesVertex m.tris[i]! m.tris[j]! &&
            !apart (m.tri3 m.tris[i]!) (m.tri3 m.tris[j]!) then return some (i, j)
  return none

/-! ### A wall that is not thin, as sampled -/

/-- A floor of the square root: `s` with `s * s ≤ n`, and `n < (s + 1) ^ 2` (Newton's method). The
check does not rely on this: it tests `s * s ≤ n` itself. -/
partial def isqrt (n : Nat) : Nat :=
  if n < 2 then n else go n
where
  /-- The steps of the method, from above. -/
  go (x : Nat) : Nat :=
    let y := (x + n / x) / 2
    if y < x then go y else x

/-- The segment into the part from the centre of the triangle `t` of the mesh, of length `w` µm
(or a little more) along the inward normal `-n`. In the scale of `3 s`, where `s` is the floor of
the length of `n`: the start is `s * (a + b + c)` and the end is the start minus `3 w n`. Gives
`s` and the two ends, or `none` if `n` is shorter than 1. -/
def Tri3.segment (t : Tri3) (w : Nat) : Option (Nat × V3 × V3) :=
  let n := t.normal
  let s := isqrt (n.dot n).toNat
  if s == 0 || !decide (s * s ≤ (n.dot n).toNat) then none else
    let g : V3 := ⟨t.1.x + t.2.1.x + t.2.2.x, t.1.y + t.2.1.y + t.2.2.y,
      t.1.z + t.2.1.z + t.2.2.z⟩
    let a : V3 := ⟨(s : Int) * g.x, (s : Int) * g.y, (s : Int) * g.z⟩
    some (s, a, ⟨a.x - 3 * (w : Int) * n.x, a.y - 3 * (w : Int) * n.y, a.z - 3 * (w : Int) * n.z⟩)

/-- Divide up: the least whole number at or above `x / d`. -/
def ceilDiv (x : Int) (d : Nat) : Int := -((-x) / (d : Int))

/-- A box in micrometres that holds a segment given in the scale `d`. -/
def segBox (d : Nat) (a b : V3) : Box :=
  ⟨⟨min (a.x / d) (b.x / d), min (a.y / d) (b.y / d), min (a.z / d) (b.z / d)⟩,
    ⟨max (ceilDiv a.x d) (ceilDiv b.x d), max (ceilDiv a.y d) (ceilDiv b.y d),
      max (ceilDiv a.z d) (ceilDiv b.z d)⟩⟩

/-- The scale `d`, the ends and the box of the segment of each triangle; `none` for a triangle
whose normal is shorter than 1. -/
def Mesh.segments (m : Mesh) (w : Nat) : Array (Option (Nat × V3 × V3 × Box)) :=
  m.tris.map fun t =>
    match (m.tri3 t).segment w with
    | none => none
    | some (s, a, b) => some (s, a, b, segBox (3 * s) a b)

/-- The directions that separate a segment from a triangle: the axes, the normal of the triangle,
the products of the segment with the edges, and (in one plane) of the normal with the edges and
with the segment. -/
def segAxes (a b : V3) (q : Tri3) : List V3 :=
  let d := b.sub a
  [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, q.normal] ++ q.edges.map (fun f => d.cross f) ++
    q.edges.map (fun f => q.normal.cross f) ++ [d.cross q.normal]

/-- A direction separates the segment from the triangle. -/
def segApart (a b : V3) (q : Tri3) : Bool := (segAxes a b q).any fun x => sepBy x (a, b, b) q

/-- The triangle `q`, in the scale `d`. -/
def Tri3.scale (q : Tri3) (d : Nat) : Tri3 :=
  let f (p : V3) : V3 := ⟨(d : Int) * p.x, (d : Int) * p.y, (d : Int) * p.z⟩
  (f q.1, f q.2.1, f q.2.2)

/-- **No thin wall, as sampled**: every triangle has a segment (its normal is not shorter than
1), and it meets no other triangle. -/
def Mesh.wallOk (m : Mesh) (w c : Nat) : Bool :=
  let S := m.segments w
  decide (0 < c) && S.all (·.isSome) &&
    gridAll c gridCap (S.map fun o => (o.map (·.2.2.2)).getD ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩) m.boxes
      fun i j => i == j ||
        match S[i]! with
        | none => false
        | some (s, a, b, _) => segApart a b ((m.tri3 m.tris[j]!).scale (3 * s))

/-- The first triangle whose segment meets another triangle, for the answer. -/
def Mesh.thin? (m : Mesh) (w c : Nat) : Option (Nat × Nat) := Id.run do
  let S := m.segments w
  let B := m.boxes
  let H := gridOf c gridCap B
  for i in [0:S.size] do
    let some (s, a, b, bx) := S[i]! | return some (i, i)
    for k in bx.cells c do
      for j in H.getD k [] do
        if i != j && !segApart a b ((m.tri3 m.tris[j]!).scale (3 * s)) then return some (i, j)
  return none

end Englib.Manufacturing.Mold
