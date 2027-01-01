/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasBrick.Defs
public import Englib.Core.FiniteElement.Tet.Defs

/-!
# Error bounds for 3D linear elasticity on tetrahedra (constitutive relation error): definitions

The definitions of `Englib.Core.FiniteElement.ElasTet` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ElasTet

open HyperTet HyperTet.Mesh
open ElasBrick (vi)

/-- A finite element result of 3D linear elasticity on `n` tetrahedra, made of `m` materials.

Tetrahedron `k` has corners `p k 0`, …, `p k 3`, in an order with `J > 0`. Its face `i` (opposite
corner `i`) is of kind `0` (shared with face `(nbr k i).2` of tetrahedron `(nbr k i).1`) or `1` (on
the surface of the solid). On a face on the surface, each part `r` of the displacement is either
fixed (`fix k i r`: `u_r = g k i r` there) or loaded by the force `t k i r`, spread evenly over the
face.

Strains and stresses are six numbers (Voigt's notation): the strain
`(ε_xx, ε_yy, ε_zz, γ_yz, γ_xz, γ_xy)`, the stress `(σ_xx, σ_yy, σ_zz, σ_yz, σ_xz, σ_xy)`, so that
the work of a stress on a strain is their dot product. The stiffness of material `j` is `C j`; `S j`
is its inverse (the compliance), with `S j = L j · diag (D j) · (L j)ᵀ`. -/
structure Mesh where
  /-- Number of tetrahedra. -/
  n : Nat
  /-- Number of materials. -/
  m : Nat
  /-- Corner `i` of tetrahedron `k`. -/
  p : Nat → Nat → Pt
  /-- The material of tetrahedron `k`. -/
  mat : Nat → Nat
  /-- The stiffness of a material (Voigt's notation). -/
  C : Nat → Fin 6 → Fin 6 → Rat
  /-- The compliance of a material: the inverse of its stiffness. -/
  S : Nat → Fin 6 → Fin 6 → Rat
  /-- The factor `L` of the compliance (`S = L D Lᵀ`). -/
  L : Nat → Fin 6 → Fin 6 → Rat
  /-- The pivots `D` of the compliance. -/
  D : Nat → Fin 6 → Rat
  /-- The load per unit of volume, part along axis `r`, a polynomial per tetrahedron. -/
  b : Nat → Nat → Poly
  /-- The finite element displacement, part along axis `r`, a polynomial per tetrahedron. -/
  u : Nat → Nat → Poly
  /-- The balanced stress, part `v < 6`, a polynomial per tetrahedron. -/
  s : Nat → Nat → Poly
  /-- A load on the strain, part `v < 6` (usually 0): the model becomes `div (C ε(u) − l) + b = 0`.
  For a part that is heated by `T`, `l = C α T`. It also bounds averages of the stress. -/
  l : Nat → Nat → Poly
  /-- The displacement on face `i` of tetrahedron `k`, part `r`, where it is fixed. -/
  g : Nat → Nat → Nat → Poly
  /-- The force on face `i` of tetrahedron `k` along axis `r`, where it is not fixed. -/
  t : Nat → Nat → Nat → Rat
  /-- The other side, for a shared face: (tetrahedron, face). -/
  nbr : Nat → Nat → Nat × Nat
  /-- Kind of face: 0 shared, 1 on the surface. -/
  kind : Nat → Nat → Nat
  /-- On a face on the surface: the part `r` of the displacement is fixed. -/
  fix : Nat → Nat → Nat → Bool

namespace Mesh

variable (M : Mesh)

/-- First corner of face `i` of tetrahedron `k`. -/
def fP (k i : Nat) : Pt := M.p k (fc i).1

/-- Second corner of face `i` of tetrahedron `k`. -/
def fQ (k i : Nat) : Pt := M.p k (fc i).2.1

/-- Third corner of face `i` of tetrahedron `k`. -/
def fR (k i : Nat) : Pt := M.p k (fc i).2.2

/-- The strain of the finite element displacement on tetrahedron `k`, part `v < 6`. -/
def eps (k v : Nat) : Poly :=
  if v = 0 then Poly3.dx (M.u k 0) else if v = 1 then Poly3.dy (M.u k 1)
  else if v = 2 then Poly3.dz (M.u k 2)
  else if v = 3 then Poly3.add (Poly3.dz (M.u k 1)) (Poly3.dy (M.u k 2))
  else if v = 4 then Poly3.add (Poly3.dz (M.u k 0)) (Poly3.dx (M.u k 2))
  else Poly3.add (Poly3.dy (M.u k 0)) (Poly3.dx (M.u k 1))

/-- The combination `Σ_w c w · f w` of six polynomials. -/
def comb (c : Fin 6 → Rat) (f : Nat → Poly) : Poly :=
  (List.finRange 6).foldr (fun w acc => Poly3.add (Poly3.smul (c w) (f w)) acc) []

/-- The mismatch `σ − C ε(u_h)` on tetrahedron `k`, part `v`. -/
def tau (k : Nat) (v : Fin 6) : Poly := sub3 (M.s k v) (comb (M.C (M.mat k) v) (M.eps k))

/-- The stress minus the load on the strain, `ρ = σ − l`: what must balance, and pull the same on
both sides of a face. -/
def r (k v : Nat) : Poly := sub3 (M.s k v) (M.l k v)

/-- Material `j` is sound: `S C = I` (checked exactly) and `S = L D Lᵀ` with every pivot `D ≥ 0`,
so the compliance, and then the stiffness, are positive definite. -/
def matOk (j : Nat) : Bool :=
  decide (MatQ.Same (MatQ.mul (M.S j) (M.C j)) MatQ.one) &&
    decide (MatQ.PSDCert (M.S j) (M.L j) (M.D j))

/-- The checks on face `i` of tetrahedron `k`, for the part of the displacement and of the traction
along axis `a`. -/
def partOk (k i a : Nat) : Bool :=
  let P := M.fP k i
  let Q := M.fQ k i
  let R := M.fR k i
  if M.kind k i = 0 then
    let k' := (M.nbr k i).1
    Poly2.isZero (PolyTet.onFace P Q R (sub3 (M.u k a) (M.u k' a))) &&
      Poly2.isZero (flux P Q R fun j => sub3 (M.r k (vi a j)) (M.r k' (vi a j)))
  else if M.fix k i a then Poly2.isZero (PolyTet.onFace P Q R (sub3 (M.u k a) (M.g k i a)))
  else Poly2.isZero (Poly2.add (flux P Q R fun j => M.r k (vi a j)) [[-(2 * M.t k i a)]])

/-- The checks on face `i` of tetrahedron `k`. A shared face: the other side names this one back, it
has the same three corners, and on it the displacement and the traction are the same on both
sides. A face on the surface: each part of the displacement is fixed to `g`, or the traction of the
stress carries the force given. -/
def faceOk (k i : Nat) : Bool :=
  (if M.kind k i = 0 then
    let k' := (M.nbr k i).1
    let i' := (M.nbr k i).2
    decide (k' < M.n) && decide (i' < 4) && decide (M.nbr k' i' = (k, i)) &&
      decide (M.kind k' i' = 0) &&
      turned (M.fP k i) (M.fQ k i) (M.fR k i) (M.fP k' i') (M.fQ k' i') (M.fR k' i')
  else decide (M.kind k i = 1)) && M.partOk k i 0 && M.partOk k i 1 && M.partOk k i 2

/-- Balance on tetrahedron `k` along axis `a`: `Σ_j ∂ρ_aj/∂x_j + b_a`, which must be 0. -/
def bal (k a : Nat) : Poly :=
  Poly3.add (Poly3.add (Poly3.dx (M.r k (vi a 0))) (Poly3.add (Poly3.dy (M.r k (vi a 1)))
    (Poly3.dz (M.r k (vi a 2))))) (M.b k a)

/-- The checks on tetrahedron `k`. -/
def tetOk (k : Nat) : Bool :=
  decide (0 < Jq (M.p k 0) (M.p k 1) (M.p k 2) (M.p k 3)) && decide (M.mat k < M.m) &&
    Poly3.isZero (M.bal k 0) && Poly3.isZero (M.bal k 1) && Poly3.isZero (M.bal k 2) &&
    M.faceOk k 0 && M.faceOk k 1 && M.faceOk k 2 && M.faceOk k 3

/-- All the checks. -/
def ok : Bool := (List.range M.m).all M.matOk && (List.range M.n).all M.tetOk

/-- The mesh `M`, with a private copy of the data of tetrahedron `k`: the same mesh (`near_eq`),
but a task that works on tetrahedron `k` does not make the others wait. -/
def near (k : Nat) : Mesh :=
  let p := Par.near4 k M.p
  let kind := Par.near4 k M.kind
  let b := Par.near4 k M.b
  let u := Par.near4 k M.u
  let s := Par.near6 k M.s
  let l := Par.near6 k M.l
  { M with p := p.get, kind := kind.get, b := b.get, u := u.get, s := s.get, l := l.get }

/-- `ok` checked on several cores (`Par.all`): the same answer (`okPar_eq`). -/
def okPar : Bool :=
  (List.range M.m).all M.matOk && Par.all (fun k => (M.near k).tetOk k) (List.range M.n)

/-- The integral of the product of two polynomials over tetrahedron `k`. -/
def mulOn (k : Nat) (p r : Poly) : Rat :=
  PolyTet.intMul p r (M.p k 0) (M.p k 1) (M.p k 2) (M.p k 3)

/-- The share of tetrahedron `k` in the bound: the integral of `τ · S τ`, with the mismatch
`τ = σ − C ε(u_h)`. The strain and the mismatch are computed once. -/
def share (k : Nat) : Rat :=
  let e := Par.near6 0 fun _ v => M.eps k v
  let t := Par.near6 0 fun _ v =>
    if h : v < 6 then sub3 (M.s k v) (comb (M.C (M.mat k) ⟨v, h⟩) (e.get 0)) else []
  (List.finRange 6).foldr
    (fun (v : Fin 6) acc => M.mulOn k (t.get 0 v) (comb (M.S (M.mat k) v) (t.get 0)) + acc) 0

/-- `eta2` with each tetrahedron's share rounded up to a short fraction, summed on several cores
(`Par.sum`). The model proves it is at least `eta2` (`eta2_le_eta2Par`). -/
def eta2Par : Rat := Par.sum (fun k => HyperTri.Mesh.upBits ((M.near k).share k)) (List.range M.n)

/-- The shape of the mesh as a mesh of `HyperTet` (only the corners and the kinds of the faces
matter), to reuse its proof that no two tetrahedra overlap. A face on the surface is of kind 2. -/
def shape : HyperTet.Mesh :=
  { n := M.n, p := M.p, a := fun _ => 1, c := fun _ => 0, f := fun _ => [], uh := fun _ => [],
    s := fun _ _ => [], g := fun _ _ => [], inflow := fun _ _ => 0, h := fun _ _ => 0,
    nbr := M.nbr,
    kind := fun k i => if M.kind k i = 0 then 0 else 2, l := fun _ _ => [] }

end Mesh

end ElasTet

end Englib
