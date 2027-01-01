/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasTet.Defs

/-!
# A proved range for a quantity of interest in 3D elasticity on tetrahedra: definitions

The definitions of `Englib.Core.FiniteElement.ElasTetGoal` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ElasTet

open HyperTet (Poly)

namespace Mesh

variable (M : Mesh)

/-- The dual problem on the same mesh: the load is the quantity of interest (`wb` on the
displacement, `wl` on its strain, and `wt` on its average over each loaded face), what is fixed is
held at 0, `zh` is its finite element solution and `ds` its balanced stress. -/
def withDual (wb wl : Nat → Nat → Poly) (wt : Nat → Nat → Nat → Rat) (zh ds : Nat → Nat → Poly) :
    Mesh :=
  { M with b := wb, l := wl, t := wt, u := zh, s := ds, g := fun _ _ _ => [] }

/-- The integral over tetrahedron `k` of `Σ_{i < m} v i · w i`. -/
def dotOn (k m : Nat) (v w : Nat → Poly) : Rat :=
  (List.range m).foldr (fun i acc => M.mulOn k (v i) (w i) + acc) 0

/-- The inside part of the share of tetrahedron `k` in the estimate: the load of the dual problem on
`u_h`, plus the load of the problem on `z_h`, less `ε(u_h) · C ε(z_h)`. Each strain is computed
once. -/
def inOn (D : Mesh) (k : Nat) : Rat :=
  let e := Par.near6 0 fun _ v => M.eps k v
  let d := Par.near6 0 fun _ v => D.eps k v
  (M.dotOn k 3 (D.b k) (M.u k) + M.dotOn k 6 (D.l k) (e.get 0)) +
    (M.dotOn k 3 (M.b k) (D.u k) + M.dotOn k 6 (M.l k) (d.get 0)) -
    (List.finRange 6).foldr
      (fun (v : Fin 6) acc => M.mulOn k (e.get 0 v) (comb (M.C (M.mat k) v) (d.get 0)) + acc) 0

/-- The force of the problem `D` on face `i` of tetrahedron `k` along axis `a`, times the average of
the polynomial `v` on the face; 0 on a shared face and where the displacement is fixed. -/
def faceLoad (D : Mesh) (v : Poly) (k i a : Nat) : Rat :=
  if M.kind k i = 0 ∨ M.fix k i a = true then 0 else
    2 * D.t k i a * PolyTet.intRef (PolyTet.onFace (M.fP k i) (M.fQ k i) (M.fR k i) v)

/-- `faceLoad` over the four faces and the three parts of a displacement. -/
def facesLoad (D : Mesh) (v : Nat → Poly) (k : Nat) : Rat :=
  (List.range 3).foldr (fun a acc => (M.faceLoad D (v a) k 0 a + M.faceLoad D (v a) k 1 a +
    M.faceLoad D (v a) k 2 a + M.faceLoad D (v a) k 3 a) + acc) 0

/-- The share of tetrahedron `k` in the estimate of the quantity of interest: the quantity of
`u_h`, plus what `z_h` says about the error of `u_h`. -/
def goalTet (D : Mesh) (k : Nat) : Rat :=
  M.inOn D k + M.facesLoad D (M.u k) k + M.facesLoad M (D.u k) k

/-- The estimate with each tetrahedron's share rounded down, summed on several cores: at most the
exact estimate, the model's `goalEst` (`goalDownPar_le`). -/
def goalDownPar (D : Mesh) : Rat :=
  Par.sum (fun k => HyperTri.Mesh.downBits ((M.near k).goalTet (D.near k) k)) (List.range M.n)

/-- The estimate with each tetrahedron's share rounded up: at least `goalEst`
(`le_goalUpPar`). -/
def goalUpPar (D : Mesh) : Rat :=
  Par.sum (fun k => HyperTri.Mesh.upBits ((M.near k).goalTet (D.near k) k)) (List.range M.n)

end Mesh

end ElasTet

end Englib
