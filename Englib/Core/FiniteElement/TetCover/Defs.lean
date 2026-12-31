/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tet.Defs

/-!
# Tetrahedra that do not overlap: definitions

The definitions of `Englib.Core.FiniteElement.TetCover` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace HyperTet

namespace Mesh

variable (M : Mesh)

/-- The dot product of two vectors. -/
def dotQ (N z : Pt) : Rat := N.1 * z.1 + N.2.1 * z.2.1 + N.2.2 * z.2.2

/-- Coordinate `j` of a point. -/
def coord (j : Fin 3) (z : Pt) : Rat := if j = 0 then z.1 else if j = 1 then z.2.1 else z.2.2

/-- The vector product of two vectors. -/
def crossV (A B : Pt) : Pt := crossQ (0, 0, 0) A B

/-- The vector `B − A`. -/
def sub (A B : Pt) : Pt := (B.1 - A.1, B.2.1 - A.2.1, B.2.2 - A.2.2)

/-- The opposite vector. -/
def neg (A : Pt) : Pt := (-A.1, -A.2.1, -A.2.2)

/-- What the check needs of one tetrahedron: a task that compares two of them reads nothing that
the other tasks read all the time. -/
structure Shape where
  /-- Corner 0. -/
  p0 : Pt
  /-- Corner 1. -/
  p1 : Pt
  /-- Corner 2. -/
  p2 : Pt
  /-- Corner 3. -/
  p3 : Pt
  /-- The corners `(P, Q, R)` of the faces on the surface. -/
  faces : List (Pt × Pt × Pt)

/-- The corners and the surface faces of tetrahedron `k`. -/
def shape (k : Nat) : Shape :=
  ⟨M.p k 0, M.p k 1, M.p k 2, M.p k 3, ([0, 1, 2, 3].filter fun i => M.kind k i != 0).map fun i =>
    (M.fP k i, M.fQ k i, M.fR k i)⟩

namespace Shape

/-- The largest value of `g` at the corners. -/
def hiOf (S : Shape) (g : Pt → Rat) : Rat := max (max (g S.p0) (g S.p1)) (max (g S.p2) (g S.p3))

/-- The smallest value of `g` at the corners. -/
def loOf (S : Shape) (g : Pt → Rat) : Rat := min (min (g S.p0) (g S.p1)) (min (g S.p2) (g S.p3))

/-- A plane perpendicular to `N` has tetrahedron `S` on the side `N` points to and `S'` on the
other side (both may touch it). -/
def sepDir (N : Pt) (S S' : Shape) : Bool :=
  (N.1 != 0 || N.2.1 != 0 || N.2.2 != 0) && decide (S'.hiOf (dotQ N) ≤ S.loOf (dotQ N))

/-- The vector products `(Q − P) × (R − P)` for the four faces, pointing out. -/
def normals (S : Shape) : List Pt :=
  [crossQ S.p1 S.p2 S.p3, crossQ S.p0 S.p3 S.p2, crossQ S.p0 S.p1 S.p3, crossQ S.p0 S.p2 S.p1]

/-- The six edges, as vectors. -/
def edges (S : Shape) : List Pt :=
  [sub S.p0 S.p1, sub S.p0 S.p2, sub S.p0 S.p3, sub S.p1 S.p2, sub S.p1 S.p3, sub S.p2 S.p3]

/-- The closed boxes around two tetrahedra have no common point. -/
def boxFar (S S' : Shape) : Bool :=
  [0, 1, 2].any fun (j : Fin 3) => decide (S.hiOf (coord j) < S'.loOf (coord j)) ||
    decide (S'.hiOf (coord j) < S.loOf (coord j))

/-- The boxes around two tetrahedra have at most their surface in common: a quick test that
settles many pairs. -/
def boxSep (S S' : Shape) : Bool :=
  [0, 1, 2].any fun (j : Fin 3) => decide (S.hiOf (coord j) ≤ S'.loOf (coord j)) ||
    decide (S'.hiOf (coord j) ≤ S.loOf (coord j))

/-- Two tetrahedra are separated by a plane: one of the box around either of them, one through a
face of either of them, or one along an edge of each. Two tetrahedra that do not overlap always
have such a plane. -/
def sep (S S' : Shape) : Bool :=
  boxSep S S' || S'.normals.any (fun N => sepDir N S S') ||
    S.normals.any (fun N => sepDir (neg N) S S') ||
    S.edges.any fun e => S'.edges.any fun e' =>
      let N := crossV e e'
      sepDir N S S' || sepDir (neg N) S S'

/-- In the plane of the triangle `P`, `Q`, `R`, one of its three sides has the triangle on one
side and the points `A`, `B`, `C` on the other. -/
def edgeSep (P Q R A B C : Pt) : Bool :=
  let N := crossQ P Q R
  [(P, Q), (Q, R), (R, P)].any fun (s : Pt × Pt) =>
    let I := crossV N (sub s.1 s.2)
    [A, B, C].all fun X => decide (dotQ I (sub s.1 X) ≤ 0)

/-- Two triangles in space do not lie on each other: they are not in the same plane, or a side of
one of them separates them there. -/
def faceApart (P Q R A B C : Pt) : Bool :=
  let N := crossQ P Q R
  !([A, B, C].all fun X => dotQ N (sub P X) == 0) || edgeSep P Q R A B C || edgeSep A B C P Q R

/-- No face of `S` on the surface lies on a face of `S'` on the surface. -/
def apart (S S' : Shape) : Bool :=
  S.faces.isEmpty || S'.faces.isEmpty || boxFar S S' || S.faces.all fun f => S'.faces.all fun f' =>
    faceApart f.1 f.2.1 f.2.2 f'.1 f'.2.1 f'.2.2

end Shape

/-- The largest value of `g` at the corners of tetrahedron `k`. -/
def hiOf (g : Pt → Rat) (k : Nat) : Rat := (M.shape k).hiOf g

/-- The smallest value of `g` at the corners of tetrahedron `k`. -/
def loOf (g : Pt → Rat) (k : Nat) : Rat := (M.shape k).loOf g

/-- Tetrahedra `k` and `k'` are separated by a plane (`Shape.sep`). -/
def sep (k k' : Nat) : Bool := (M.shape k).sep (M.shape k')

/-- No face of `k` on the surface lies on a face of `k'` on the surface (`Shape.apart`). -/
def apart (k k' : Nat) : Bool := (M.shape k).apart (M.shape k')

/-- **Every pair of tetrahedra is separated by a plane**: no two of them overlap. -/
def sepOk : Bool :=
  (List.range M.n).all fun k => (List.range k).all fun k' => M.sep k k'

/-- **No hidden crack**: no two faces on the surface (fixed or insulated) of different tetrahedra
lie on each other. Two such faces would mean that two parts of the mesh touch there without being
joined, and the mesh would describe a cut through the solid instead of its surface. -/
def crackOk : Bool :=
  (List.range M.n).all fun k => (List.range k).all fun k' => M.apart k k'

/-! ### The fast check, on a grid -/

/-- A cell of a grid in space. -/
abbrev Cell := Int × Int × Int

/-- An entry of the grid: a cell, a tetrahedron whose box meets it, and the first cell of that
box. -/
abbrev Entry := Cell × Cell × Nat

/-- The number of the grid step of size `h` that holds the coordinate `x`. -/
def stepOf (h x : Rat) : Int := (x / h).floor

/-- The cell of the grid of step `h` with the smallest coordinates that the box around `k`
meets. -/
def loCell (h : Rat) (k : Nat) : Cell :=
  (stepOf h (M.loOf (coord 0) k), stepOf h (M.loOf (coord 1) k), stepOf h (M.loOf (coord 2) k))

/-- The numbers from `a` to `b`. -/
def span (a b : Int) : List Int := (List.range (b - a + 1).toNat).map fun (i : Nat) => a + (i : Int)

/-- The entries of tetrahedron `k` in the grid of step `h`: one for each cell its box meets. -/
def entriesOf (h : Rat) (k : Nat) : List Entry :=
  let a := M.loCell h k
  (span a.1 (stepOf h (M.hiOf (coord 0) k))).flatMap fun x =>
    (span a.2.1 (stepOf h (M.hiOf (coord 1) k))).flatMap fun y =>
      (span a.2.2 (stepOf h (M.hiOf (coord 2) k))).map fun z => ((x, y, z), a, k)

/-- The order of cells: by `x`, then `y`, then `z`. -/
def cellLe (e f : Entry) : Bool :=
  e.1.1 < f.1.1 || (e.1.1 = f.1.1 && (e.1.2.1 < f.1.2.1 ||
    (e.1.2.1 = f.1.2.1 && e.1.2.2 ≤ f.1.2.2)))

/-- The first cell that two boxes have in common, from the first cell of each. -/
def home (a b : Cell) : Cell := (max a.1 b.1, max a.2.1 b.2.1, max a.2.2 b.2.2)

/-- The pairs of tetrahedra to compare, added to `acc`: from a sorted list of entries, each pair
in a common cell, taken only in the first cell that the two boxes have in common. -/
def pairs : List Entry → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | e :: rest, acc => pairs rest ((rest.takeWhile fun f => f.1 == e.1).foldl
      (fun acc f => if home e.2.1 f.2.1 == e.1 then (max e.2.2 f.2.2, min e.2.2 f.2.2) :: acc
        else acc) acc)

/-- Every entry of the grid of step `h`, sorted by cell. -/
def gridEntries (h : Rat) : List Entry :=
  ((List.range M.n).flatMap (M.entriesOf h)).mergeSort cellLe

/-- The two tests on a pair of tetrahedra. -/
def pairOk (x : Nat × Nat) : Bool := M.sep x.1 x.2 && M.apart x.1 x.2

/-- `sepOk` and `crackOk` checked on a grid of step `h`, on several cores: only tetrahedra whose
boxes meet a common cell are compared. -/
def coverGrid (h : Rat) : Bool :=
  let S := ((List.range M.n).map M.shape).toArray
  let at' (k : Nat) : Shape := if h : k < S.size then S[k] else M.shape k
  decide (0 < h) && Par.all (fun x => x.1.sep x.2 && x.1.apart x.2)
    ((pairs (M.gridEntries h) []).map fun x => (at' x.1, at' x.2))

/-- A grid step for the mesh: the average size of the boxes around the tetrahedra, rounded up to a
short fraction (any step above 0 gives the same claim; this one only keeps the work small). `1`
for a mesh of points. -/
def gridStep : Rat :=
  let s := (List.range M.n).foldl (fun s k => HyperTri.Mesh.upBits (s +
    ((M.hiOf (coord 0) k - M.loOf (coord 0) k) + (M.hiOf (coord 1) k - M.loOf (coord 1) k) +
      (M.hiOf (coord 2) k - M.loOf (coord 2) k)))) 0
  if 0 < s then HyperTri.Mesh.upBits (s / (3 * M.n)) else 1

/-- **No two tetrahedra overlap and there is no hidden crack**, as checkers test it: the same
claim as `sepOk` and `crackOk`, with work close to proportional to the number of tetrahedra for
usual meshes, instead of its square. -/
def coverOk : Bool := M.coverGrid M.gridStep

end Mesh

end HyperTet

end Englib
