/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tet.Defs

/-!
# A proved range for a quantity of interest on a mesh of tetrahedra: definitions

The definitions of `Englib.Core.FiniteElement.TetGoal` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace HyperTet

namespace Mesh

variable (M : Mesh)

/-- The dual problem on the same mesh: the load is the quantity of interest (`w0` on `u`, `w` on
its slope, and `ws` on its average over each face that is not fixed), the fixed faces are held at
0, the exchange coefficients are the same, `zh` is its finite element solution and `ds` its balanced
flux. -/
def withDual (w0 : Nat → Poly) (w : Nat → Fin 3 → Poly) (ws : Nat → Nat → Rat) (zh : Nat → Poly)
    (ds : Nat → Fin 3 → Poly) : Mesh :=
  { M with f := w0, l := w, inflow := ws, uh := zh, s := ds, g := fun _ _ => [] }

/-- The integral over tetrahedron `k` of the sum of three products of polynomials. -/
def dotOn (k : Nat) (v w : Fin 3 → Poly) : Rat :=
  M.mulOn k (v 0) (w 0) + M.mulOn k (v 1) (w 1) + M.mulOn k (v 2) (w 2)

/-- The load of the problem `D` applied to the polynomial `v` on tetrahedron `k`: the integral of
`f v + F · ∇v`. -/
def loadOn (D : Mesh) (v : Poly) (k : Nat) : Rat :=
  M.mulOn k (D.f k) v + M.dotOn k (D.l k) fun j => der j v

/-- The integral of `a ∇u_h · ∇z_h + c u_h z_h` over tetrahedron `k`. -/
def formOn (D : Mesh) (k : Nat) : Rat :=
  M.a k * M.dotOn k (fun j => der j (M.uh k)) (fun j => der j (D.uh k)) +
    M.c k * M.mulOn k (M.uh k) (D.uh k)

/-- The inside part of the share of tetrahedron `k` in the estimate. -/
def inOn (D : Mesh) (k : Nat) : Rat :=
  M.loadOn D (M.uh k) k + M.loadOn M (D.uh k) k - M.formOn D k

/-- The inflow of the problem `D` through face `i` of tetrahedron `k`, times the average of the
polynomial `v` on the face. -/
def faceLoad (D : Mesh) (v : Poly) (k i : Nat) : Rat :=
  if M.kind k i = 1 ∨ M.kind k i = 3 then
    2 * D.inflow k i * PolyTet.intRef (PolyTet.onFace (M.fP k i) (M.fQ k i) (M.fR k i) v)
  else 0

/-- What the exchange on face `i` of tetrahedron `k` adds to the form: `h` times the average of
`u_h z_h` on a face of kind 3, and 0 for the others. -/
def faceForm (D : Mesh) (k i : Nat) : Rat :=
  if M.kind k i = 3 then
    let on := PolyTet.onFace (M.fP k i) (M.fQ k i) (M.fR k i)
    2 * M.h k i * PolyTet.intRef (Poly2.mul (on (M.uh k)) (on (D.uh k)))
  else 0

/-- The share of tetrahedron `k` in the estimate of the quantity of interest: the quantity of
`u_h`, plus what `z_h` says about the error of `u_h`. -/
def goalTet (D : Mesh) (k : Nat) : Rat :=
  M.inOn D k +
    (M.faceLoad D (M.uh k) k 0 + M.faceLoad D (M.uh k) k 1 + M.faceLoad D (M.uh k) k 2 +
      M.faceLoad D (M.uh k) k 3) +
    (M.faceLoad M (D.uh k) k 0 + M.faceLoad M (D.uh k) k 1 + M.faceLoad M (D.uh k) k 2 +
      M.faceLoad M (D.uh k) k 3) -
    (M.faceForm D k 0 + M.faceForm D k 1 + M.faceForm D k 2 + M.faceForm D k 3)

/-- The estimate with each tetrahedron's share rounded down, summed on several cores: at most the
exact estimate, the model's `goalEst` (`goalDownPar_le`). -/
def goalDownPar (D : Mesh) : Rat :=
  Par.sum (fun k => HyperTri.Mesh.downBits ((M.near k).goalTet (D.near k) k)) (List.range M.n)

/-- The estimate with each tetrahedron's share rounded up: at least `goalEst`
(`le_goalUpPar`). -/
def goalUpPar (D : Mesh) : Rat :=
  Par.sum (fun k => HyperTri.Mesh.upBits ((M.near k).goalTet (D.near k) k)) (List.range M.n)

end Mesh

end HyperTet

end Englib
