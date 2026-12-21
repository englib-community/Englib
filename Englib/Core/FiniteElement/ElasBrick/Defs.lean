/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Three.Defs
public import Englib.Core.MatQ.Defs
public import Englib.Core.FiniteElement.Tri.Defs

/-!
# Error bounds for 3D linear elasticity on bricks (constitutive relation error): definitions

The definitions of `Englib.Core.FiniteElement.ElasBrick` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ElasBrick

open Poly3

/-- The part of the stress (Voigt's notation: `σ_xx, σ_yy, σ_zz, σ_yz, σ_xz, σ_xy`) that acts
along axis `r` on a face across axis `a` (`r, a < 3`): `σ_ra`. -/
def vi (r a : Nat) : Nat := if r = a then r else 6 - r - a

/-- A polynomial in `x`, `y`, `z` on the plane where coordinate `a` is `t`: a polynomial in the
other two coordinates, in order (`(y, z)`, `(x, z)` or `(x, y)`). -/
def onPlane (a : Nat) (p : List (List (List Rat))) (t : Rat) : List (List Rat) :=
  if a = 0 then atX p t else if a = 1 then atY p t else atZ p t

/-- Difference of two polynomials in three variables. -/
def sub3 (p r : List (List (List Rat))) : List (List (List Rat)) := add p (smul (-1) r)

/-- Two polynomials in two variables are the same. -/
def same (p q : List (List Rat)) : Bool := Poly2.isZero (Poly2.add p (Poly2.smul (-1) q))

/-- A finite element result of 3D linear elasticity on `n` bricks.

Brick `k` is the box `[lo k 0, hi k 0] × [lo k 1, hi k 1] × [lo k 2, hi k 2]`. Its face `f < 6`
is across axis `f / 2`, on the low side if `f` is even and on the high side if it is odd. A face
is of kind `0` (shared with face `(nbr k f).2` of brick `(nbr k f).1`, the same rectangle) or `1`
(on the boundary of the solid). On a face on the boundary, each part `r` of the displacement is
either fixed (`fix k f r`: `u_r = g r` there) or loaded by the traction `t k f r` (force per unit
of area along axis `r`).

Strains and stresses are written as six numbers (Voigt's notation): the strain
`(ε_xx, ε_yy, ε_zz, γ_yz, γ_xz, γ_xy)` with `γ_yz = ∂u_y/∂z + ∂u_z/∂y` and so on, the stress
`(σ_xx, σ_yy, σ_zz, σ_yz, σ_xz, σ_xy)`, so that the work of a stress on a strain is their dot
product. The material of brick `k` is the stiffness `C k` (stress `= C` strain); `S k` is its
inverse (the compliance), with `S k = L k · diag (D k) · (L k)ᵀ`. -/
structure Mesh where
  /-- Number of bricks. -/
  n : Nat
  /-- The low corner of brick `k`, coordinate `a`. -/
  lo : Nat → Nat → Rat
  /-- The high corner of brick `k`, coordinate `a`. -/
  hi : Nat → Nat → Rat
  /-- The stiffness of brick `k` (Voigt's notation). -/
  C : Nat → Fin 6 → Fin 6 → Rat
  /-- The compliance of brick `k`: the inverse of `C k`. -/
  S : Nat → Fin 6 → Fin 6 → Rat
  /-- The factor `L` of the compliance (`S = L D Lᵀ`). -/
  L : Nat → Fin 6 → Fin 6 → Rat
  /-- The pivots `D` of the compliance. -/
  D : Nat → Fin 6 → Rat
  /-- The load per unit of volume in brick `k`, part along axis `r`. -/
  b : Nat → Nat → List (List (List Rat))
  /-- The finite element displacement in brick `k`, part along axis `r`. -/
  u : Nat → Nat → List (List (List Rat))
  /-- The balanced stress in brick `k`, part `v < 6` (Voigt's notation). -/
  s : Nat → Nat → List (List (List Rat))
  /-- The displacement where fixed, part along axis `r`. -/
  g : Nat → List (List (List Rat))
  /-- The other side of a shared face: (brick, face). -/
  nbr : Nat → Nat → Nat × Nat
  /-- Kind of face: 0 shared, 1 on the boundary. -/
  kind : Nat → Nat → Nat
  /-- On a face on the boundary: the part `r` of the displacement is fixed. -/
  fix : Nat → Nat → Nat → Bool
  /-- On a face on the boundary: the traction, part along axis `r` (force per unit of area). -/
  t : Nat → Nat → Nat → List (List (List Rat))

namespace Mesh

variable (M : Mesh)

/-- The plane of face `f` of brick `k`: the coordinate `f / 2` there. -/
def pl (k f : Nat) : Rat := if f % 2 = 1 then M.hi k (f / 2) else M.lo k (f / 2)

/-- The sign of the outer normal of face `f`: `1` on the high side, `-1` on the low side. -/
def sg (f : Nat) : Rat := if f % 2 = 1 then 1 else -1

/-- The strain of the finite element displacement in brick `k`, part `v < 6`. -/
def eps (k v : Nat) : List (List (List Rat)) :=
  let u := M.u k
  if v = 0 then dx (u 0) else if v = 1 then dy (u 1) else if v = 2 then dz (u 2)
  else if v = 3 then add (dz (u 1)) (dy (u 2)) else if v = 4 then add (dz (u 0)) (dx (u 2))
  else add (dy (u 0)) (dx (u 1))

/-- The stress of the finite element displacement, part `v`: `Σ_w C v w ε_w`. -/
def ceps (k : Nat) (v : Fin 6) : List (List (List Rat)) :=
  (List.finRange 6).foldr (fun w acc => add (smul (M.C k v w) (M.eps k w)) acc) []

/-- The mismatch `σ − C ε(u_h)` in brick `k`, part `v`. -/
def tau (k : Nat) (v : Fin 6) : List (List (List Rat)) := sub3 (M.s k v) (M.ceps k v)

/-- The derivative along axis `a` of a polynomial. -/
def dAx (a : Nat) (p : List (List (List Rat))) : List (List (List Rat)) :=
  if a = 0 then dx p else if a = 1 then dy p else dz p

/-- Balance in brick `k` along axis `r`: `Σ_a ∂σ_ra/∂a + b_r`, which must be 0. -/
def bal (k r : Nat) : List (List (List Rat)) :=
  add (add (add (dx (M.s k (vi r 0))) (dy (M.s k (vi r 1)))) (dz (M.s k (vi r 2)))) (M.b k r)

/-- The material of brick `k` is sound: `S C = I` (checked exactly) and `S = L D Lᵀ` with every
pivot `D ≥ 0`, so the compliance, and then the stiffness, are positive definite. -/
def matOk (k : Nat) : Bool :=
  decide (MatQ.Same (MatQ.mul (M.S k) (M.C k)) MatQ.one) &&
    decide (MatQ.PSDCert (M.S k) (M.L k) (M.D k))

/-- The two faces `f` of `k` and `f'` of `k'` are the same rectangle on the same plane, on
opposite sides of their bricks. -/
def sameFace (k f k' f' : Nat) : Bool :=
  let a := f / 2
  decide (f' / 2 = a) && decide (f' % 2 ≠ f % 2) && decide (M.pl k f = M.pl k' f') &&
    (List.range 3).all fun c => c == a || (M.lo k c == M.lo k' c && M.hi k c == M.hi k' c)

/-- The checks on face `f` of brick `k`, by kind. A shared face: the other side names this one
back, the two faces are the same rectangle, and on it the displacement is the same seen from
both bricks, and so is the traction of the stress. A face on the boundary: each part of the
displacement is fixed to `g`, or the traction of the stress, part by part, is the load. -/
def faceOk (k f : Nat) : Bool :=
  let a := f / 2
  let x := M.pl k f
  if M.kind k f = 0 then
    let k' := (M.nbr k f).1
    let f' := (M.nbr k f).2
    decide (k' < M.n) && decide (f' < 6) && decide (M.nbr k' f' = (k, f)) &&
      decide (M.kind k' f' = 0) && M.sameFace k f k' f' &&
      (List.range 3).all fun r =>
        same (onPlane a (M.u k r) x) (onPlane a (M.u k' r) x) &&
        same (onPlane a (M.s k (vi r a)) x) (onPlane a (M.s k' (vi r a)) x)
  else if M.kind k f = 1 then
    (List.range 3).all fun r =>
      if M.fix k f r then same (onPlane a (M.u k r) x) (onPlane a (M.g r) x)
      else same (onPlane a (smul (sg f) (M.s k (vi r a))) x) (onPlane a (M.t k f r) x)
  else false

/-- The checks on brick `k`. -/
def brickOk (k : Nat) : Bool :=
  (List.range 3).all (fun a => decide (M.lo k a < M.hi k a)) && M.matOk k &&
    (List.range 3).all (fun r => isZero (M.bal k r)) && (List.range 6).all (M.faceOk k)

/-- All the checks. -/
def ok : Bool := (List.range M.n).all M.brickOk

/-- `ok` checked on several cores (`Par.all`): the same answer (`okPar_eq`). -/
def okPar : Bool := Par.all M.brickOk (List.range M.n)

/-- `τ · S τ` in brick `k` with `τ = σ − C ε(u_h)`: the density of the bound. -/
def q (k : Nat) : List (List (List Rat)) :=
  let t := M.tau k
  (List.finRange 6).foldr (fun v acc => add (mul (t v)
    ((List.finRange 6).foldr (fun w acc' => add (smul (M.S k v w) (t w)) acc') [])) acc) []

/-- The share of brick `k` in the bound: `∫ τ · S τ` over the brick. -/
def share (k : Nat) : Rat :=
  intBox (M.q k) (M.lo k 0) (M.hi k 0) (M.lo k 1) (M.hi k 1) (M.lo k 2) (M.hi k 2)

/-- `eta2` with each brick's share rounded up by `upBits`, summed on several cores
(`Par.sum`). The model proves it equals `eta2Up` (`eta2Par_eq`), which is at least `eta2`. -/
def eta2Par : Rat := Par.sum (fun k => HyperTri.Mesh.upBits (M.share k)) (List.range M.n)

end Mesh

end ElasBrick

end Englib
