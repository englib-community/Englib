/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tri.Defs

/-!
# Proved ranges for a quantity of interest on a triangle mesh: definitions

The definitions of `Englib.Core.FiniteElement.TriGoal` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace HyperTri

namespace Mesh

variable (M : Mesh)

/-- The dual problem on the same mesh: the load is the quantity of interest (`w0`, and the load
on the slope `wx`, `wy`), the fixed sides are held at 0, `zh` is its finite element solution and
`dsx`, `dsy` its balanced flux. -/
def withDual (w0 wx wy zh dsx dsy : Nat → List (List Rat)) : Mesh :=
  { M with f := w0, fx := wx, fy := wy, uh := zh, sx := dsx, sy := dsy, g := [] }

open Poly2 PolyTri

/-- `Q(u_h)` on triangle `k`, as a polynomial: `w₀ u_h + wₓ ∂u_h/∂x + w_y ∂u_h/∂y`. -/
def goalPoly (D : Mesh) (k : Nat) : List (List Rat) :=
  add (mul (D.f k) (M.uh k)) (add (mul (D.fx k) (dx (M.uh k))) (mul (D.fy k) (dy (M.uh k))))

/-- The rest `R` on triangle `k`, as a polynomial:
`f z_h + F · ∇z_h − a ∇u_h · ∇z_h − c u_h z_h`. -/
def restPoly (D : Mesh) (k : Nat) : List (List Rat) :=
  sub2 (add (mul (M.f k) (D.uh k)) (add (mul (M.fx k) (dx (D.uh k))) (mul (M.fy k) (dy (D.uh k)))))
    (add (smul (M.a k) (add (mul (dx (M.uh k)) (dx (D.uh k))) (mul (dy (M.uh k)) (dy (D.uh k)))))
      (smul (M.c k) (mul (M.uh k) (D.uh k))))

/-- **The estimate** `Q(u_h) + R`, computed with fractions.
Over `Rat`, the model's `goalEst` (`goalEstQ_eq`). -/
def goalEstQ (D : Mesh) : Rat :=
  (List.ofFn fun k : Fin M.n => intTri (M.goalPoly D k) (M.p k 0) (M.p k 1) (M.p k 2) +
    intTri (M.restPoly D k) (M.p k 0) (M.p k 1) (M.p k 2)).sum

end Mesh

end HyperTri

end Englib

