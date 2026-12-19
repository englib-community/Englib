/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tri.Defs

/-!
# A proved lower bound on the error, and the effectivity of an estimate: definitions

The definitions of `Englib.Core.FiniteElement.TriLower` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace HyperTri

namespace Mesh

variable (M : Mesh)

open Poly2 PolyTri

/-- `x` rounded down to a short fraction (`upBits` of `−x`, negated): at most `x`. -/
def downBits (x : Rat) : Rat := -upBits (-x)

/-- The checks on side `i` of triangle `k` for a test function `w` (one polynomial per
triangle): on a shared side, `w` is the same seen from both triangles; on a fixed side, `w = 0`;
on an insulated side, nothing. -/
def testSideOk (w : Nat → List (List Rat)) (k i : Nat) : Bool :=
  if M.kind k i = 0 then
    z1 (onSide (M.p k i) (M.p k (nx i)) (sub2 (w k) (w (M.nbr k i).1)))
  else if M.kind k i = 2 then z1 (onSide (M.p k i) (M.p k (nx i)) (w k))
  else true

/-- `w` is a test function: continuous across the shared sides and 0 on the fixed sides. -/
def testOk (w : Nat → List (List Rat)) : Bool :=
  (List.range M.n).all fun k => M.testSideOk w k 0 && M.testSideOk w k 1 && M.testSideOk w k 2

/-- The residual of `u_h` tested with `w`, on triangle `k`, as a polynomial:
`f w + F · ∇w − a ∇u_h · ∇w − c u_h w`. Its integral over the mesh is `∫ (a ∇e · ∇w + c e w)`
for the error `e = u − u_h` of every solution `u`. -/
def resPoly (w : Nat → List (List Rat)) (k : Nat) : List (List Rat) :=
  sub2 (add (mul (M.f k) (w k)) (add (mul (M.fx k) (dx (w k))) (mul (M.fy k) (dy (w k)))))
    (add (smul (M.a k) (add (mul (dx (M.uh k)) (dx (w k))) (mul (dy (M.uh k)) (dy (w k)))))
      (smul (M.c k) (mul (M.uh k) (w k))))

/-- The energy density of `w` on triangle `k`, as a polynomial: `a |∇w|² + c w²`. -/
def normPoly (w : Nat → List (List Rat)) (k : Nat) : List (List Rat) :=
  add (smul (M.a k) (add (mul (dx (w k)) (dx (w k))) (mul (dy (w k)) (dy (w k)))))
    (smul (M.c k) (mul (w k) (w k)))

/-- The residual `r = Σ ∫ resPoly` with each triangle's share rounded down (`downBits`), summed
on several cores: at most the exact sum. -/
def lowerResPar (w : Nat → List (List Rat)) : Rat :=
  Par.sum (fun k => downBits (intTri (M.resPoly w k) (M.p k 0) (M.p k 1) (M.p k 2)))
    (List.range M.n)

/-- The energy `N = Σ ∫ (a |∇w|² + c w²)` of `w`, each triangle's share rounded up (`upBits`),
summed on several cores: at least the exact sum. -/
def lowerNormPar (w : Nat → List (List Rat)) : Rat :=
  Par.sum (fun k => upBits (intTri (M.normPoly w k) (M.p k 0) (M.p k 1) (M.p k 2)))
    (List.range M.n)

/-- The same mesh and solution with another flux `(rsx, rsy)`, such as a recovered one. -/
def withFlux (rsx rsy : Nat → List (List Rat)) : Mesh := { M with sx := rsx, sy := rsy }

/-- The estimate `Σ ∫ |σ* − a ∇u_h|² / a` of a flux `σ*` that need not balance (a recovered
flux, as in Zienkiewicz–Zhu), each triangle's share rounded down: at most the exact value. The
value rounded up is `(M.withFlux rsx rsy).eta2Par`. -/
def recDownPar (rsx rsy : Nat → List (List Rat)) : Rat :=
  Par.sum (fun k => downBits (intTri ((M.withFlux rsx rsy).q k) (M.p k 0) (M.p k 1) (M.p k 2)))
    (List.range M.n)

end Mesh

end HyperTri

end Englib
