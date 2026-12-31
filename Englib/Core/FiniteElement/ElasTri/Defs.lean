/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tri.Defs

/-!
# A proved bound on the error of plane elasticity on a triangle mesh: definitions

The definitions of `Englib.Core.FiniteElement.ElasTri` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ElasTri

open Poly2 PolyTri HyperTri.Mesh

/-- A finite element result of plane elasticity on a mesh of `n` triangles.

Triangle `k` has corners `p k 0`, `p k 1`, `p k 2` (counterclockwise). Its side `i` goes from
corner `i` to corner `HyperTri.nx i`; it is of kind `0` (shared with side `(nbr k i).2` of
triangle `(nbr k i).1`) or `1` (on the edge of the region). On a side on the edge, each part of
the displacement is either fixed (`fixX`, `fixY`: `u = g` there) or loaded by the pressure `pr`
and the shear `sh` of that side.

Strains and stresses are written as three numbers (Voigt's notation): the strain
`(∂u_x/∂x, ∂u_y/∂y, ∂u_x/∂y + ∂u_y/∂x)` and the stress `(σ_xx, σ_yy, σ_xy)`, so that the work of
a stress on a strain is their dot product. The material of triangle `k` is the matrix
`C k i j` (`i, j < 3`), stress `= C` strain. -/
structure Mesh where
  /-- Number of triangles. -/
  n : Nat
  /-- Corner `i` of triangle `k`. -/
  p : Nat → Nat → Rat × Rat
  /-- The stiffness of triangle `k`, row `i`, column `j` (Voigt's notation). -/
  C : Nat → Nat → Nat → Rat
  /-- The load per unit of area, part along `x`, a polynomial per triangle. -/
  bx : Nat → List (List Rat)
  /-- The load per unit of area, part along `y`. -/
  by_ : Nat → List (List Rat)
  /-- The finite element displacement, part along `x`, a polynomial per triangle. -/
  ux : Nat → List (List Rat)
  /-- The finite element displacement, part along `y`. -/
  uy : Nat → List (List Rat)
  /-- The balanced stress `σ_xx`, a polynomial per triangle. -/
  sxx : Nat → List (List Rat)
  /-- The balanced stress `σ_yy`. -/
  syy : Nat → List (List Rat)
  /-- The balanced stress `σ_xy`. -/
  sxy : Nat → List (List Rat)
  /-- The displacement on the fixed sides, part along `x`. -/
  gx : List (List Rat)
  /-- The displacement on the fixed sides, part along `y`. -/
  gy : List (List Rat)
  /-- The other side, for a shared side: (triangle, side). -/
  nbr : Nat → Nat → Nat × Nat
  /-- Kind of side: 0 shared, 1 on the edge. -/
  kind : Nat → Nat → Nat
  /-- On a side on the edge: the part along `x` of the displacement is fixed. -/
  fixX : Nat → Nat → Bool
  /-- On a side on the edge: the part along `y` of the displacement is fixed. -/
  fixY : Nat → Nat → Bool
  /-- On a side on the edge: the pressure (force per unit of length, pushing into the region), a
  polynomial in `x` and `y`. -/
  pr : Nat → Nat → List (List Rat)
  /-- On a side on the edge: the shear (force per unit of length, along the side from its corner
  `i` to its corner `nx i`), a polynomial in `x` and `y`. -/
  sh : Nat → Nat → List (List Rat)

namespace Mesh

variable (M : Mesh)

/-- The strain of the finite element displacement on triangle `k`, part `i` (Voigt's notation):
`∂u_x/∂x`, `∂u_y/∂y`, `∂u_x/∂y + ∂u_y/∂x`. -/
def eps (k i : Nat) : List (List Rat) :=
  if i = 0 then dx (M.ux k) else if i = 1 then dy (M.uy k) else add (dy (M.ux k)) (dx (M.uy k))

/-- The balanced stress on triangle `k`, part `i`: `σ_xx`, `σ_yy`, `σ_xy`. -/
def sig (k i : Nat) : List (List Rat) :=
  if i = 0 then M.sxx k else if i = 1 then M.syy k else M.sxy k

/-- The stress of the finite element displacement, part `i`: `Σ_j C i j ε_j`. -/
def ceps (k i : Nat) : List (List Rat) :=
  add (smul (M.C k i 0) (M.eps k 0)) (add (smul (M.C k i 1) (M.eps k 1))
    (smul (M.C k i 2) (M.eps k 2)))

/-- The mismatch `σ − C ε(u_h)` on triangle `k`, part `i`. -/
def tau (k i : Nat) : List (List Rat) := sub2 (M.sig k i) (M.ceps k i)

/-- The determinant of the stiffness of triangle `k`. -/
def det (k : Nat) : Rat :=
  let c := M.C k
  c 0 0 * (c 1 1 * c 2 2 - c 1 2 * c 2 1) - c 0 1 * (c 1 0 * c 2 2 - c 1 2 * c 2 0) +
    c 0 2 * (c 1 0 * c 2 1 - c 1 1 * c 2 0)

/-- The compliance of triangle `k` (the inverse of the stiffness), part `(i, j)` with `i ≤ j`,
by the adjugate; `Sm` makes it symmetric. -/
def sUp (k i j : Nat) : Rat :=
  let c := M.C k
  let d := M.det k
  if i = 0 ∧ j = 0 then (c 1 1 * c 2 2 - c 1 2 * c 2 1) / d
  else if i = 0 ∧ j = 1 then -(c 0 1 * c 2 2 - c 0 2 * c 2 1) / d
  else if i = 0 then (c 0 1 * c 1 2 - c 0 2 * c 1 1) / d
  else if i = 1 ∧ j = 1 then (c 0 0 * c 2 2 - c 0 2 * c 2 0) / d
  else if i = 1 then -(c 0 0 * c 1 2 - c 0 2 * c 1 0) / d
  else (c 0 0 * c 1 1 - c 0 1 * c 1 0) / d

/-- The compliance of triangle `k`, part `(i, j)`: symmetric by construction. -/
def Sm (k i j : Nat) : Rat := if i ≤ j then M.sUp k i j else M.sUp k j i

/-- First pivot of the compliance (`Sm = L D Lᵀ`). -/
def d0 (k : Nat) : Rat := M.Sm k 0 0

/-- Second pivot of the compliance. -/
def d1 (k : Nat) : Rat := M.Sm k 1 1 - M.Sm k 0 1 ^ 2 / M.d0 k

/-- The part `(2, 1)` of the factor `L` of the compliance. -/
def l21 (k : Nat) : Rat := (M.Sm k 1 2 - M.Sm k 0 1 * M.Sm k 0 2 / M.d0 k) / M.d1 k

/-- Third pivot of the compliance. -/
def d2 (k : Nat) : Rat := M.Sm k 2 2 - M.Sm k 0 2 ^ 2 / M.d0 k - M.l21 k ^ 2 * M.d1 k

/-- The material of triangle `k` is sound: the compliance is the inverse of the stiffness
(`Sm C = I`, checked exactly) and its three pivots are above 0 (so it is positive definite). -/
def matOk (k : Nat) : Bool :=
  (List.range 3).all (fun i => (List.range 3).all fun j =>
    M.Sm k i 0 * M.C k 0 j + M.Sm k i 1 * M.C k 1 j + M.Sm k i 2 * M.C k 2 j ==
      if i = j then 1 else 0) &&
    decide (0 < M.d0 k) && decide (0 < M.d1 k) && decide (0 < M.d2 k)

/-- The force per unit of the side parameter on side `i` of triangle `k`, part along `x`, as a
polynomial in `t`: `|PQ|` times the traction, which is `−pr ν₁ + sh (Q₁ − P₁)` with
`ν = (Q₂ − P₂, −(Q₁ − P₁))`, the outer normal times `|PQ|`. No square root is needed. -/
def loadX (k i : Nat) : List Rat :=
  let P := M.p k i
  let Q := M.p k (HyperTri.nx i)
  Poly.add (Poly.smul (-(Q.2 - P.2)) (onSide P Q (M.pr k i)))
    (Poly.smul (Q.1 - P.1) (onSide P Q (M.sh k i)))

/-- The force per unit of the side parameter, part along `y`: `−pr ν₂ + sh (Q₂ − P₂)`. -/
def loadY (k i : Nat) : List Rat :=
  let P := M.p k i
  let Q := M.p k (HyperTri.nx i)
  Poly.add (Poly.smul (Q.1 - P.1) (onSide P Q (M.pr k i)))
    (Poly.smul (Q.2 - P.2) (onSide P Q (M.sh k i)))

/-- The checks on side `i` of triangle `k`, by kind. A shared side: the two triangles meet
corner to corner, the displacement is the same on both, and so is the traction of the stress
(the flow of each of its rows). A side on the edge: each part of the displacement is fixed to
`g`, or the traction of the stress, part by part, is the load. -/
def sideOk (k i : Nat) : Bool :=
  let P := M.p k i
  let Q := M.p k (HyperTri.nx i)
  if M.kind k i = 0 then
    let k' := (M.nbr k i).1
    let i' := (M.nbr k i).2
    decide (k' < M.n) && decide (i' < 3) && decide (M.nbr k' i' = (k, i)) &&
      decide (M.kind k' i' = 0) && decide (M.p k' i' = Q) && decide (M.p k' (HyperTri.nx i') = P) &&
      z1 (onSide P Q (sub2 (M.ux k) (M.ux k'))) && z1 (onSide P Q (sub2 (M.uy k) (M.uy k'))) &&
      z1 (flux P Q (sub2 (M.sxx k) (M.sxx k')) (sub2 (M.sxy k) (M.sxy k'))) &&
      z1 (flux P Q (sub2 (M.sxy k) (M.sxy k')) (sub2 (M.syy k) (M.syy k')))
  else if M.kind k i = 1 then
    (if M.fixX k i then z1 (onSide P Q (sub2 (M.ux k) M.gx))
      else z1 (Poly.add (flux P Q (M.sxx k) (M.sxy k)) (Poly.smul (-1) (M.loadX k i)))) &&
    (if M.fixY k i then z1 (onSide P Q (sub2 (M.uy k) M.gy))
      else z1 (Poly.add (flux P Q (M.sxy k) (M.syy k)) (Poly.smul (-1) (M.loadY k i))))
  else false

/-- Balance on triangle `k`, part along `x`: `∂σ_xx/∂x + ∂σ_xy/∂y + b_x`, which must be 0. -/
def balX (k : Nat) : List (List Rat) := add (add (dx (M.sxx k)) (dy (M.sxy k))) (M.bx k)

/-- Balance on triangle `k`, part along `y`: `∂σ_xy/∂x + ∂σ_yy/∂y + b_y`, which must be 0. -/
def balY (k : Nat) : List (List Rat) := add (add (dx (M.sxy k)) (dy (M.syy k))) (M.by_ k)

/-- The checks on triangle `k`. -/
def triOk (k : Nat) : Bool :=
  decide (0 < Jq (M.p k 0) (M.p k 1) (M.p k 2)) && M.matOk k && isZero (M.balX k) &&
    isZero (M.balY k) && M.sideOk k 0 && M.sideOk k 1 && M.sideOk k 2

/-- All the checks. -/
def ok : Bool := (List.range M.n).all M.triOk

/-- `ok` checked on several cores (`Par.all`): the same answer (`okPar_eq`). -/
def okPar : Bool := Par.all M.triOk (List.range M.n)

/-- `(σ − C ε(u_h)) · Sm (σ − C ε(u_h))` on triangle `k`: the density of the bound. -/
def q (k : Nat) : List (List Rat) :=
  let t := M.tau k
  add (add (smul (M.Sm k 0 0) (mul (t 0) (t 0)))
      (add (smul (M.Sm k 1 1) (mul (t 1) (t 1))) (smul (M.Sm k 2 2) (mul (t 2) (t 2)))))
    (smul 2 (add (smul (M.Sm k 0 1) (mul (t 0) (t 1)))
      (add (smul (M.Sm k 0 2) (mul (t 0) (t 2))) (smul (M.Sm k 1 2) (mul (t 1) (t 2))))))

/-- `eta2` with each triangle's share rounded up by `upBits`, summed on several cores
(`Par.sum`). The model proves it equals `eta2Up` (`eta2Par_eq`), which is at least `eta2`. -/
def eta2Par : Rat :=
  Par.sum (fun k => upBits (intTriZ (M.q k) (M.p k 0) (M.p k 1) (M.p k 2))) (List.range M.n)

/-- The shape of the mesh as a mesh of `HyperTri` (only the corners and the kinds of the sides
matter), to reuse its proof that no two triangles overlap. A side on the edge is of kind 2. -/
def shape : HyperTri.Mesh :=
  { n := M.n, p := M.p, a := fun _ => 1, c := fun _ => 0, f := fun _ => [], uh := fun _ => [],
    sx := fun _ => [], sy := fun _ => [], g := [], nbr := M.nbr,
    kind := fun k i => if M.kind k i = 0 then 0 else 2, fx := fun _ => [], fy := fun _ => [] }

end Mesh

end ElasTri

end Englib
