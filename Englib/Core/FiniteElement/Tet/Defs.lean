/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Tet.Defs
public import Englib.Core.FiniteElement.Tri.Defs

/-!
# A proved bound on the error of finite elements on a mesh of tetrahedra: definitions

The definitions of `Englib.Core.FiniteElement.Tet` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace HyperTet

/-- A point in space with rational coordinates, as `(x, (y, z))`. -/
abbrev Pt := Rat × Rat × Rat

/-- A polynomial in `x`, `y` and `z`. -/
abbrev Poly := List (List (List Rat))

/-- The three corners of face `i`, the one opposite corner `i`, in the order for which
`(Q − P) × (R − P)` points out of a tetrahedron with `J > 0`. -/
def fc (i : Nat) : Nat × Nat × Nat :=
  if i = 0 then (1, 2, 3) else if i = 1 then (0, 3, 2) else if i = 2 then (0, 1, 3) else (0, 2, 1)

/-- The partial derivative in direction `j`. -/
def der (j : Fin 3) (p : Poly) : Poly :=
  if j = 0 then Poly3.dx p else if j = 1 then Poly3.dy p else Poly3.dz p

/-- A finite element result on a mesh of `n` tetrahedra. Tetrahedron `k` has corners `p k 0`, …,
`p k 3`, in an order with `J > 0`. Its face `i` (opposite corner `i`) is of kind `0` (shared with
face `(nbr k i).2` of tetrahedron `(nbr k i).1`), `1` (a given inflow, 0 for an insulated face),
`2` (fixed) or `3` (exchange: what flows in is `inflow − h u`, for example heat lost to the air). -/
structure Mesh where
  /-- Number of tetrahedra. -/
  n : Nat
  /-- Corner `i` of tetrahedron `k`. -/
  p : Nat → Nat → Pt
  /-- Coefficient `a` (for example a conductivity), per tetrahedron. -/
  a : Nat → Rat
  /-- Coefficient `c` (for example an absorption), per tetrahedron. -/
  c : Nat → Rat
  /-- Source `f`, a polynomial per tetrahedron. -/
  f : Nat → Poly
  /-- The approximate solution `u_h`, a polynomial per tetrahedron. -/
  uh : Nat → Poly
  /-- The balanced flux `σ`: its part along direction `j`, a polynomial per tetrahedron. -/
  s : Nat → Fin 3 → Poly
  /-- The value `g` on face `i` of tetrahedron `k`, for a fixed face. -/
  g : Nat → Nat → Poly
  /-- The amount that flows in through face `i` of tetrahedron `k`, spread evenly over it, for a
  face of kind 1 (for heat, a power; 0 for an insulated face). For a face of kind 3, the amount that
  would flow in if `u` were 0 there: with surroundings at `v`, it is `h v`. -/
  inflow : Nat → Nat → Rat
  /-- For a face of kind 3: the exchange coefficient of the whole face, what flows out for each unit
  of `u` (for heat, a power per degree: the film coefficient times the area). -/
  h : Nat → Nat → Rat
  /-- The other side, for a shared face: (tetrahedron, face). -/
  nbr : Nat → Nat → Nat × Nat
  /-- Kind of face: 0 shared, 1 given inflow, 2 fixed, 3 exchange. -/
  kind : Nat → Nat → Nat
  /-- A load on the slope, `F`, per tetrahedron (usually 0): the model becomes
  `−div (a ∇u − F) + c u = f`. It is used to bound averages of the slope. -/
  l : Nat → Fin 3 → Poly

namespace Mesh

variable (M : Mesh)

/-- The vector product `(Q − P) × (R − P)`. -/
def crossQ (P Q R : Pt) : Pt :=
  let a := Q.1 - P.1
  let b := Q.2.1 - P.2.1
  let c := Q.2.2 - P.2.2
  let d := R.1 - P.1
  let e := R.2.1 - P.2.1
  let f := R.2.2 - P.2.2
  (b * f - c * e, (c * d - a * f, a * e - b * d))

/-- Six times the signed volume of the tetrahedron with the given corners. -/
def Jq (P0 P1 P2 P3 : Pt) : Rat :=
  let N := crossQ P0 P2 P3
  (P1.1 - P0.1) * N.1 + (P1.2.1 - P0.2.1) * N.2.1 + (P1.2.2 - P0.2.2) * N.2.2

/-- Corners of face `i` of tetrahedron `k`. -/
def fP (k i : Nat) : Pt := M.p k (fc i).1

/-- Second corner of face `i` of tetrahedron `k`. -/
def fQ (k i : Nat) : Pt := M.p k (fc i).2.1

/-- Third corner of face `i` of tetrahedron `k`. -/
def fR (k i : Nat) : Pt := M.p k (fc i).2.2

/-- Difference of two polynomials. -/
def sub3 (p r : Poly) : Poly := Poly3.add p (Poly3.smul (-1) r)

/-- The part of the field `s` along the vector `N`. -/
def along (N : Pt) (s : Fin 3 → Poly) : Poly :=
  Poly3.add (Poly3.smul N.1 (s 0))
    (Poly3.add (Poly3.smul N.2.1 (s 1)) (Poly3.smul N.2.2 (s 2)))

/-- The flow of the field `s` through the face with corners `P`, `Q`, `R`, per unit of the
reference triangle: a polynomial in the position on the face. -/
def flux (P Q R : Pt) (s : Fin 3 → Poly) : List (List Rat) :=
  PolyTet.onFace P Q R (along (crossQ P Q R) s)

/-- The flux minus the load on the slope, `ρ = σ − F`: what must balance and flow
continuously. -/
def r (k : Nat) (j : Fin 3) : Poly := sub3 (M.s k j) (M.l k j)

/-- `(P', Q', R')` are the corners `P`, `Q`, `R` with two of them exchanged: the same face seen
from its other side. -/
def turned (P Q R P' Q' R' : Pt) : Bool :=
  decide (P' = P ∧ Q' = R ∧ R' = Q) || decide (P' = R ∧ Q' = Q ∧ R' = P) ||
    decide (P' = Q ∧ Q' = P ∧ R' = R)

/-- The checks on face `i` of tetrahedron `k`, by kind. -/
def faceOk (k i : Nat) : Bool :=
  let P := M.fP k i
  let Q := M.fQ k i
  let R := M.fR k i
  if M.kind k i = 0 then
    let k' := (M.nbr k i).1
    let i' := (M.nbr k i).2
    decide (k' < M.n) && decide (i' < 4) && decide (M.nbr k' i' = (k, i)) &&
      decide (M.kind k' i' = 0) && turned P Q R (M.fP k' i') (M.fQ k' i') (M.fR k' i') &&
      Poly2.isZero (PolyTet.onFace P Q R (sub3 (M.uh k) (M.uh k'))) &&
      Poly2.isZero (flux P Q R fun j => sub3 (M.r k j) (M.r k' j))
  else if M.kind k i = 1 then
    Poly2.isZero (Poly2.add (flux P Q R (M.r k)) [[-(2 * M.inflow k i)]])
  else if M.kind k i = 2 then Poly2.isZero (PolyTet.onFace P Q R (sub3 (M.uh k) (M.g k i)))
  else decide (M.kind k i = 3) && decide (0 < M.h k i)

/-- Balance on tetrahedron `k`: `f + div ρ − c u_h`, which must be 0. -/
def bal (k : Nat) : Poly :=
  Poly3.add (Poly3.add (M.f k) (Poly3.add (der 0 (M.r k 0))
    (Poly3.add (der 1 (M.r k 1)) (der 2 (M.r k 2))))) (Poly3.smul (-M.c k) (M.uh k))

/-- The checks on tetrahedron `k`. -/
def tetOk (k : Nat) : Bool :=
  decide (0 < Jq (M.p k 0) (M.p k 1) (M.p k 2) (M.p k 3)) && decide (0 < M.a k) &&
    decide (0 ≤ M.c k) && Poly3.isZero (M.bal k) && M.faceOk k 0 && M.faceOk k 1 &&
    M.faceOk k 2 && M.faceOk k 3

/-- All the checks. -/
def ok : Bool := (List.range M.n).all M.tetOk

/-- The mesh `M`, with a private copy of the data of tetrahedron `k`: the same mesh (`near_eq`),
but a task that works on tetrahedron `k` does not make the others wait. -/
def near (k : Nat) : Mesh :=
  let p := Par.near4 k M.p
  let kind := Par.near4 k M.kind
  let a := Par.near k M.a
  let c := Par.near k M.c
  let f := Par.near k M.f
  let uh := Par.near k M.uh
  let s := Par.near3 k M.s
  let l := Par.near3 k M.l
  { M with p := p.get, kind := kind.get, a := a.get, c := c.get, f := f.get, uh := uh.get,
           s := s.get, l := l.get }

/-- The mesh `M`, with its source, its solution and its flux computed once and kept: the same mesh
(`tab_eq`). -/
def tab : Mesh :=
  let f := Par.tab M.n M.f
  let uh := Par.tab M.n M.uh
  let s := Par.tab M.n fun k => (M.s k 0, M.s k 1, M.s k 2)
  { M with
    f := f.get
    uh := uh.get
    s := fun k j => let t := s.get k; if j = 0 then t.1 else if j = 1 then t.2.1 else t.2.2 }

/-- `ok` checked on several cores (`Par.all`): the same answer (`okPar_eq`). -/
def okPar : Bool := Par.all (fun k => (M.near k).tetOk k) (List.range M.n)

/-- The mismatch `σ − a ∇u_h` on tetrahedron `k`, part along direction `j`. -/
def t (k : Nat) (j : Fin 3) : Poly := sub3 (M.s k j) (Poly3.smul (M.a k) (der j (M.uh k)))

/-- The integral of the product of two polynomials over tetrahedron `k`. -/
def mulOn (k : Nat) (p r : Poly) : Rat :=
  PolyTet.intMul p r (M.p k 0) (M.p k 1) (M.p k 2) (M.p k 3)

/-- The inside part of the share of tetrahedron `k` in the bound: the integral of
`|σ − a ∇u_h|² / a`. -/
def volShare (k : Nat) : Rat :=
  (M.mulOn k (M.t k 0) (M.t k 0) + M.mulOn k (M.t k 1) (M.t k 1) +
    M.mulOn k (M.t k 2) (M.t k 2)) / M.a k

/-- The mismatch on a face of kind 3, per unit of the reference triangle: the flow of `ρ` out of the
face, less what would flow in with `u = u_h`, which is `inflow − h u_h` spread over the face. -/
def faceMiss (k i : Nat) : List (List Rat) :=
  let P := M.fP k i
  let Q := M.fQ k i
  let R := M.fR k i
  Poly2.add (flux P Q R (M.r k)) (Poly2.add [[-(2 * M.inflow k i)]]
    (Poly2.smul (2 * M.h k i) (PolyTet.onFace P Q R (M.uh k))))

/-- The share of face `i` of tetrahedron `k` in the bound: the integral of the square of `faceMiss`
over `2 h` for a face of kind 3, and 0 for the others. -/
def faceShare (k i : Nat) : Rat :=
  if M.kind k i = 3 then
    let m := M.faceMiss k i
    PolyTet.intRef (Poly2.mul m m) / (2 * M.h k i)
  else 0

/-- The share of tetrahedron `k` in the bound: the inside and its faces. -/
def share (k : Nat) : Rat :=
  M.volShare k + (M.faceShare k 0 + M.faceShare k 1 + M.faceShare k 2 + M.faceShare k 3)

/-- `eta2` with each tetrahedron's share rounded up to a short fraction, summed on several cores
(`Par.sum`). The model proves it is at least `eta2` (`eta2_le_eta2Par`). -/
def eta2Par : Rat := Par.sum (fun k => HyperTri.Mesh.upBits ((M.near k).share k)) (List.range M.n)

end Mesh

end HyperTet

end Englib
