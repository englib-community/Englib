/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Factorial.Defs
public import Englib.Core.FiniteElement.Tri.Defs

/-!
# Triangles that do not overlap: definitions

The definitions of `Englib.Core.FiniteElement.TriCover` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

namespace HyperTri

namespace Mesh

variable (M : Mesh)

/-- The value at `z` of the affine function `L z = α z.1 + β z.2 + γ`, given as `(α, β, γ)`. -/
def lin (L : Rat × Rat × Rat) (z : Rat × Rat) : Rat := L.1 * z.1 + L.2.1 * z.2 + L.2.2

/-- The line `L = 0` has triangle `k` on the side `L ≥ 0` and triangle `k'` on the side
`L ≤ 0`. -/
def sepBy (L : Rat × Rat × Rat) (k k' : Nat) : Bool :=
  (L.1 != 0 || L.2.1 != 0) &&
    [0, 1, 2].all (fun i => decide (0 ≤ lin L (M.p k i))) &&
    [0, 1, 2].all (fun i => decide (lin L (M.p k' i) ≤ 0))

/-- The candidate lines through the sides of two triangles: those of `k` (with `k` on the
side `L ≥ 0`) and those of `k'` (with `k'` on the side `L ≤ 0`). -/
def cands (k k' : Nat) : List (Rat × Rat × Rat) :=
  ([0, 1, 2].flatMap fun i =>
    let P := M.p k i
    let Q := M.p k (nx i)
    [(-(Q.2 - P.2), Q.1 - P.1, (Q.2 - P.2) * P.1 - (Q.1 - P.1) * P.2)]) ++
  ([0, 1, 2].flatMap fun i =>
    let P := M.p k' i
    let Q := M.p k' (nx i)
    [((Q.2 - P.2), -(Q.1 - P.1), -((Q.2 - P.2) * P.1 - (Q.1 - P.1) * P.2))])

/-- The largest `x` of the corners of triangle `k`. -/
def maxX (k : Nat) : Rat := max (M.p k 0).1 (max (M.p k 1).1 (M.p k 2).1)

/-- The smallest `x` of the corners of triangle `k`. -/
def minX (k : Nat) : Rat := min (M.p k 0).1 (min (M.p k 1).1 (M.p k 2).1)

/-- The largest `y` of the corners of triangle `k`. -/
def maxY (k : Nat) : Rat := max (M.p k 0).2 (max (M.p k 1).2 (M.p k 2).2)

/-- The smallest `y` of the corners of triangle `k`. -/
def minY (k : Nat) : Rat := min (M.p k 0).2 (min (M.p k 1).2 (M.p k 2).2)

/-- The boxes around triangles `k` and `k'` meet at most on an edge: a quick test that settles
most pairs of triangles far apart. -/
def boxSep (k k' : Nat) : Bool :=
  decide (M.maxX k ≤ M.minX k') || decide (M.maxX k' ≤ M.minX k) ||
    decide (M.maxY k ≤ M.minY k') || decide (M.maxY k' ≤ M.minY k)

/-- Triangles `k` and `k'` are separated by one of the candidate lines. -/
def sep (k k' : Nat) : Bool := M.boxSep k k' || (M.cands k k').any fun L => M.sepBy L k k'

/-- **Every pair of triangles is separated by a line**: no two triangles overlap. -/
def sepOk : Bool :=
  (List.range M.n).all fun k => (List.range k).all fun k' => M.sep k k'

/-- Point `Z` lies on the side from `P` to `Q`, strictly between its two ends. -/
def inSide (P Q Z : Rat × Rat) : Bool :=
  (Q.1 - P.1) * (Z.2 - P.2) - (Q.2 - P.2) * (Z.1 - P.1) == 0 &&
    decide (0 < (Z.1 - P.1) * (Q.1 - P.1) + (Z.2 - P.2) * (Q.2 - P.2)) &&
    decide ((Z.1 - P.1) * (Q.1 - P.1) + (Z.2 - P.2) * (Q.2 - P.2) <
      (Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2)

/-- **No hanging corner on the edge**: no corner of any triangle lies strictly inside a side that
is not shared (fixed or insulated). Such a corner would mean that the side is in fact partly
shared, and the mesh would describe a cut through the region instead of its edge. -/
def hangOk : Bool :=
  (List.range M.n).all fun k => [0, 1, 2].all fun i => M.kind k i == 0 ||
    (List.range M.n).all fun k' => [0, 1, 2].all fun j =>
      !inSide (M.p k i) (M.p k (nx i)) (M.p k' j)

/-- `sep` with the larger index first, so that the order of the two triangles does not
matter. -/
def sepSym (a b : Nat) : Bool := M.sep (max a b) (min a b)

/-- The cell of a grid of step `h` that holds the coordinate `x`. -/
def cellOf (h x : Rat) : Int := (x / h).floor

/-- The cells of the grid of step `h` that the box around triangle `k` meets. -/
def cellsOf (h : Rat) (k : Nat) : List (Int × Int) :=
  let x0 := cellOf h (M.minX k)
  let y0 := cellOf h (M.minY k)
  (List.range (cellOf h (M.maxX k) - x0 + 1).toNat).flatMap fun (i : Nat) =>
    (List.range (cellOf h (M.maxY k) - y0 + 1).toNat).map fun (j : Nat) =>
      (x0 + (i : Int), y0 + (j : Int))

/-- The order of cells: by column, then by row. -/
def cellLe (e f : (Int × Int) × Nat) : Bool := e.1.1 < f.1.1 || (e.1.1 = f.1.1 && e.1.2 ≤ f.1.2)

/-- Every pair (cell, triangle) of the grid of step `h`, sorted by cell. -/
def gridEntries (h : Rat) : List ((Int × Int) × Nat) :=
  ((List.range M.n).flatMap fun k => (M.cellsOf h k).map fun c => (c, k)).mergeSort cellLe

/-- Compare each entry with the later entries of the same cell. -/
def gridSweep : List ((Int × Int) × Nat) → Bool
  | [] => true
  | e :: rest => (rest.takeWhile fun f => f.1 == e.1).all (fun f => M.sepSym e.2 f.2) &&
    gridSweep rest

/-- **No two triangles overlap**, checked on a grid of step `h`: only triangles whose boxes meet
a common cell are compared (the others are separated by a vertical or horizontal line). The same
claim as `sepOk` (`sepOk_of_sepGrid`), with work close to proportional to the number of
triangles for usual meshes, instead of its square. -/
def sepGrid (h : Rat) : Bool := decide (0 < h) && M.gridSweep (M.gridEntries h)

/-- A side on the edge, as its two ends. -/
abbrev Side := (Rat × Rat) × (Rat × Rat)

/-- The smallest `x` of a side. -/
def sideLo (s : Side) : Rat := min s.1.1 s.2.1

/-- The largest `x` of a side. -/
def sideHi (s : Side) : Rat := max s.1.1 s.2.1

/-- The sweep for hanging corners: sides sorted by `sideLo`, corners by `x`. Corners left of
the current side are dropped for good (they are left of every later side too); only the
corners within the `x` span of the side are tested. -/
def hangSweep : List Side → List (Rat × Rat) → Bool
  | [], _ => true
  | s :: ss, pts =>
    let pts' := pts.dropWhile fun Z => decide (Z.1 < sideLo s)
    (pts'.takeWhile fun Z => decide (Z.1 ≤ sideHi s)).all (fun Z => !inSide s.1 s.2 Z) &&
      hangSweep ss pts'

/-- The sides on the edge (fixed or insulated). -/
def edgeSides : List Side :=
  (List.range M.n).flatMap fun k =>
    ([0, 1, 2].filter fun i => M.kind k i != 0).map fun i => (M.p k i, M.p k (nx i))

/-- The corners of all triangles. -/
def corners : List (Rat × Rat) := (List.range M.n).flatMap fun k => [0, 1, 2].map (M.p k)

/-- **No hanging corner on the edge**, checked by sort and sweep: the same claim as `hangOk`
(`hangOk_of_hangFast`), testing each side only against the corners within its `x` span. -/
def hangFast : Bool :=
  hangSweep (M.edgeSides.mergeSort fun s t => decide (sideLo s ≤ sideLo t))
    (M.corners.mergeSort fun Z W => decide (Z.1 ≤ W.1))

end Mesh

end HyperTri

end Englib

namespace Englib

namespace HyperTri

namespace Mesh

variable (M : Mesh)

/-- A grid step for the mesh: the average size of the boxes around the triangles, rounded up
to a short fraction (any step above 0 gives the same claim; this one only keeps the work small:
a few cells per triangle, a few triangles per cell). `1` for a mesh of points.
Over `Rat`, the model's `gridStep` (`gridStepQ_eq`). -/
def gridStepQ : Rat :=
  let s := (List.ofFn fun (j : Fin M.n) => (fun k : Nat => (M.maxX k - M.minX k +
      (M.maxY k - M.minY k))) j).sum
  if 0 < s then upBits (s / (2 * M.n)) else 1

/-- The overlap check as checkers run it: `sepGrid` with step `gridStep`.
Over `Rat`, the model's `sepFast` (`sepFastQ_eq`). -/
def sepFastQ : Bool := M.sepGrid M.gridStepQ

end Mesh

end HyperTri

end Englib
