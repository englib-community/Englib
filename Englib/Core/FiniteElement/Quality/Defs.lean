/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Parallel.Defs

/-!
# Mesh quality: definitions

The definitions of `Englib.Core.FiniteElement.Quality` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib. The geometry is written for any
type of numbers: the checker runs it on integers (each element's corners scaled by a common
denominator, which changes no sign and no angle), the theorems on fractions.
-/

@[expose] public section

namespace Englib

namespace MeshQuality

section Generic

variable {α : Type} [Zero α] [Add α] [Sub α] [Mul α]

/-- Coordinate `j` of a point (0 if it is missing). -/
def co (p : List α) (j : Nat) : α := p.getD j 0

/-- The difference `p − q` of two points with `n` coordinates. -/
def vsub (n : Nat) (p q : List α) : List α := (List.range n).map fun j => co p j - co q j

/-- The dot product of two vectors. -/
def vdot (u v : List α) : α := (List.zipWith (· * ·) u v).sum

/-- The cross product of two vectors of the plane: `u₀ v₁ − u₁ v₀`. -/
def cross2 (u v : List α) : α := co u 0 * co v 1 - co u 1 * co v 0

/-- The cross product of two vectors of space. -/
def cross3 (u v : List α) : List α :=
  [co u 1 * co v 2 - co u 2 * co v 1, co u 2 * co v 0 - co u 0 * co v 2,
    co u 0 * co v 1 - co u 1 * co v 0]

/-- Corner `i` of an element. -/
def pt (P : List (List α)) (i : Nat) : List α := P.getD i []

end Generic

/-- The shapes of elements: triangles and quadrilaterals in the plane, tetrahedra in space. -/
inductive Shape where
  /-- A triangle, corners counterclockwise. -/
  | tri
  /-- A quadrilateral, corners counterclockwise. -/
  | quad
  /-- A tetrahedron, corners `0, 1, 2` counterclockwise seen from corner 3. -/
  | tet
  deriving DecidableEq, Repr

/-- The number of corners of a shape. -/
def Shape.corners : Shape → Nat
  | .tri => 3
  | .quad => 4
  | .tet => 4

/-- The number of coordinates of its points. -/
def Shape.dim : Shape → Nat
  | .tet => 3
  | _ => 2

/-- The edges of a tetrahedron, each with the two other corners. -/
def tetEdges : List (Nat × Nat × Nat × Nat) :=
  [(0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 2, 0), (2, 3, 0, 1)]

section Generic

variable {α : Type} [Zero α] [Add α] [Sub α] [Mul α]

/-- The pairs of vectors whose angles are the element's angles:
* a triangle or a quadrilateral, at each corner, the two sides from it;
* a tetrahedron, at each edge `ab` with the other corners `c`, `d`, the normals
  `(b − a) × (c − a)` and `(b − a) × (d − a)` of its two faces there, whose angle is the
  dihedral angle at the edge. -/
def anglePairs : Shape → List (List α) → List (List α × List α)
  | .tri, P => (List.range 3).map fun i =>
      (vsub 2 (pt P ((i + 1) % 3)) (pt P i), vsub 2 (pt P ((i + 2) % 3)) (pt P i))
  | .quad, P => (List.range 4).map fun i =>
      (vsub 2 (pt P ((i + 1) % 4)) (pt P i), vsub 2 (pt P ((i + 3) % 4)) (pt P i))
  | .tet, P => tetEdges.map fun (a, b, c, d) =>
      (cross3 (vsub 3 (pt P b) (pt P a)) (vsub 3 (pt P c) (pt P a)),
        cross3 (vsub 3 (pt P b) (pt P a)) (vsub 3 (pt P d) (pt P a)))

/-- The Jacobian determinants to be positive:
* a triangle: twice its area, `(p₁ − p₀) × (p₂ − p₀)`;
* a quadrilateral: the Jacobian of its bilinear map at each corner,
  `(p_{i+1} − p_i) × (p_{i−1} − p_i)`;
* a tetrahedron: six times its volume, `((p₁ − p₀) × (p₂ − p₀)) · (p₃ − p₀)`. -/
def jacs : Shape → List (List α) → List α
  | .tri, P => [cross2 (vsub 2 (pt P 1) (pt P 0)) (vsub 2 (pt P 2) (pt P 0))]
  | .quad, P => (List.range 4).map fun i =>
      cross2 (vsub 2 (pt P ((i + 1) % 4)) (pt P i)) (vsub 2 (pt P ((i + 3) % 4)) (pt P i))
  | .tet, P => [vdot (cross3 (vsub 3 (pt P 1) (pt P 0)) (vsub 3 (pt P 2) (pt P 0)))
      (vsub 3 (pt P 3) (pt P 0))]

/-- The edges of an element, as vectors. -/
def edgeVecs : Shape → List (List α) → List (List α)
  | .tri, P => (List.range 3).map fun i => vsub 2 (pt P ((i + 1) % 3)) (pt P i)
  | .quad, P => (List.range 4).map fun i => vsub 2 (pt P ((i + 1) % 4)) (pt P i)
  | .tet, P => tetEdges.map fun (a, b, _, _) => vsub 3 (pt P b) (pt P a)

end Generic

/-- Whether `u · v ≤ c |u| |v|`, exactly (squares, no roots, integers): the cosine of the angle
between `u` and `v` is at most `c`. -/
def cosLe (u v : List Int) (c : Rat) : Bool :=
  let d := vdot u v
  let s := vdot u u * vdot v v
  let q : Int := c.den
  if 0 ≤ c.num then decide (d ≤ 0) || decide (d * d * (q * q) ≤ c.num * c.num * s)
  else decide (d < 0) && decide (c.num * c.num * s ≤ d * d * (q * q))

/-- Whether `u · v ≥ c |u| |v|`, exactly: the cosine of the angle between `u` and `v` is at
least `c`. -/
def cosGe (u v : List Int) (c : Rat) : Bool :=
  let d := vdot u v
  let s := vdot u u * vdot v v
  let q : Int := c.den
  if c.num ≤ 0 then decide (0 ≤ d) || decide (d * d * (q * q) ≤ c.num * c.num * s)
  else decide (0 < d) && decide (c.num * c.num * s ≤ d * d * (q * q))

/-- The claims about every element beyond positive Jacobians: the cosine of every angle at most
`minCos` (angles at least some `α` with `cos α ≥ minCos`) and at least `maxCos`, and every edge
at most `√maxEdge2` long. -/
structure Claims where
  /-- An upper bound of the cosine of every angle, if claimed. -/
  minCos : Option Rat
  /-- A lower bound of the cosine of every angle, if claimed. -/
  maxCos : Option Rat
  /-- An upper bound of the square of every edge length, if claimed. -/
  maxEdge2 : Option Rat

/-- Whether an element with integer corners, the true ones times `D`, has positive Jacobians and
meets the claims (an edge `e` here is `D` times the true one). -/
def elemOkI (s : Shape) (C : Claims) (Q : List (List Int)) (D : Nat) : Bool :=
  (jacs s Q).all (0 < ·) &&
    (match C.minCos with
      | none => true
      | some c => (anglePairs s Q).all fun p => cosLe p.1 p.2 c) &&
    (match C.maxCos with
      | none => true
      | some c => (anglePairs s Q).all fun p => cosGe p.1 p.2 c) &&
    (match C.maxEdge2 with
      | none => true
      | some h => (edgeVecs s Q).all fun e =>
          decide (vdot e e * (h.den : Int) ≤ h.num * ((D * D : Nat) : Int)))

/-- A common denominator of the coordinates of the corners of an element. -/
def denOf (P : List (List Rat)) : Nat :=
  P.foldl (fun a p => p.foldl (fun a x => Nat.lcm a x.den) a) 1

/-- The corners times `D`, as integers (`D` a multiple of every denominator). -/
def scaleInt (D : Nat) (P : List (List Rat)) : List (List Int) :=
  P.map (·.map fun x => x.num * ((D / x.den : Nat) : Int))

/-- Whether one element has positive Jacobians and meets the claims, tested in integers after
scaling its corners by a common denominator. -/
def elemOk (s : Shape) (C : Claims) (P : List (List Rat)) : Bool :=
  elemOkI s C (scaleInt (denOf P) P) (denOf P)

/-- The corners of an element, from the array of all nodes. -/
def corners (N : Array (List Rat)) (e : List Nat) : List (List Rat) := e.map fun i => N.getD i []

/-- Whether every element of a mesh has positive Jacobians and meets the claims (on several
cores: the elements are independent). -/
def meshOk (s : Shape) (C : Claims) (N : Array (List Rat)) (E : List (List Nat)) : Bool :=
  Par.all (fun e => elemOk s C (corners N e)) E

end MeshQuality

end Englib
