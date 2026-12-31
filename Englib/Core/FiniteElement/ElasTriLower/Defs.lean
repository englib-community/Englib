/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasTri.Defs
public import Englib.Core.FiniteElement.TriLower.Defs

/-!
# A lower bound on the error of plane elasticity, and the effectivity of a stress estimate:
# definitions

The definitions of `Englib.Core.FiniteElement.ElasTriLower` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ElasTri

namespace Mesh

variable (M : Mesh)

open Poly2 PolyTri HyperTri.Mesh

/-- The checks on side `i` of triangle `k` for a test displacement `(w1, w2)` (one polynomial
per triangle for each part): on a shared side, each part is the same seen from both triangles;
on a side on the edge, each fixed part is 0. -/
def testSideOk (w1 w2 : Nat → List (List Rat)) (k i : Nat) : Bool :=
  let P := M.p k i
  let Q := M.p k (HyperTri.nx i)
  if M.kind k i = 0 then
    let k' := (M.nbr k i).1
    z1 (onSide P Q (sub2 (w1 k) (w1 k'))) && z1 (onSide P Q (sub2 (w2 k) (w2 k')))
  else
    (!M.fixX k i || z1 (onSide P Q (w1 k))) && (!M.fixY k i || z1 (onSide P Q (w2 k)))

/-- `(w1, w2)` is a test displacement: continuous across the shared sides and 0 where the
displacement is fixed. -/
def testOk (w1 w2 : Nat → List (List Rat)) : Bool :=
  (List.range M.n).all fun k =>
    M.testSideOk w1 w2 k 0 && M.testSideOk w1 w2 k 1 && M.testSideOk w1 w2 k 2

/-- The strain of the test displacement on triangle `k`, part `i` (Voigt's notation). -/
def epsW (w1 w2 : Nat → List (List Rat)) (k i : Nat) : List (List Rat) :=
  if i = 0 then dx (w1 k) else if i = 1 then dy (w2 k) else add (dy (w1 k)) (dx (w2 k))

/-- The residual of `u_h` tested with `w` inside triangle `k`, as a polynomial:
`b · w − C ε(u_h) · ε(w)`. -/
def resPoly (w1 w2 : Nat → List (List Rat)) (k : Nat) : List (List Rat) :=
  sub2 (add (mul (M.bx k) (w1 k)) (mul (M.by_ k) (w2 k)))
    (add (mul (M.ceps k 0) (epsW w1 w2 k 0))
      (add (mul (M.ceps k 1) (epsW w1 w2 k 1)) (mul (M.ceps k 2) (epsW w1 w2 k 2))))

/-- The work of the loads of side `i` of triangle `k` on `w`: on a side on the edge, for each
part not fixed, `∫₀¹ load(t) w(t) dt` (the load times the length of the side, `loadX`,
`loadY`); 0 on a shared side. -/
def edgeRes (w1 w2 : Nat → List (List Rat)) (k i : Nat) : Rat :=
  let P := M.p k i
  let Q := M.p k (HyperTri.nx i)
  if M.kind k i = 1 then
    (if M.fixX k i then 0 else Poly.integralQ (Poly.mul (M.loadX k i) (onSide P Q (w1 k))) 0 1) +
      (if M.fixY k i then 0 else Poly.integralQ (Poly.mul (M.loadY k i) (onSide P Q (w2 k))) 0 1)
  else 0

/-- The share of triangle `k` in the residual: the integral of `resPoly` and the work of the
loads on its sides. -/
def resTri (w1 w2 : Nat → List (List Rat)) (k : Nat) : Rat :=
  intTriZ (M.resPoly w1 w2 k) (M.p k 0) (M.p k 1) (M.p k 2) +
    (M.edgeRes w1 w2 k 0 + M.edgeRes w1 w2 k 1 + M.edgeRes w1 w2 k 2)

/-- The energy density of `w` on triangle `k`, as a polynomial: `ε(w) · C ε(w)`. -/
def normPoly (w1 w2 : Nat → List (List Rat)) (k : Nat) : List (List Rat) :=
  let e := epsW w1 w2 k
  let ce (i : Nat) : List (List Rat) :=
    add (smul (M.C k i 0) (e 0)) (add (smul (M.C k i 1) (e 1)) (smul (M.C k i 2) (e 2)))
  add (mul (ce 0) (e 0)) (add (mul (ce 1) (e 1)) (mul (ce 2) (e 2)))

/-- The residual `r = Σ resTri`, each triangle's share rounded down (`downBits`), summed on
several cores: at most the exact sum. -/
def lowerResPar (w1 w2 : Nat → List (List Rat)) : Rat :=
  Par.sum (fun k => downBits (M.resTri w1 w2 k)) (List.range M.n)

/-- The energy `N = Σ ∫ ε(w) · C ε(w)` of `w`, each triangle's share rounded up (`upBits`),
summed on several cores: at least the exact sum. -/
def lowerNormPar (w1 w2 : Nat → List (List Rat)) : Rat :=
  Par.sum (fun k => upBits (intTriZ (M.normPoly w1 w2 k) (M.p k 0) (M.p k 1) (M.p k 2)))
    (List.range M.n)

/-- The same mesh and displacement with another stress `(rxx, ryy, rxy)`, such as a recovered
one. -/
def withStress (rxx ryy rxy : Nat → List (List Rat)) : Mesh :=
  { M with sxx := rxx, syy := ryy, sxy := rxy }

/-- The estimate `Σ ∫ (σ* − C ε(u_h)) · S (σ* − C ε(u_h))` of a stress `σ*` that need not
balance (a recovered stress, as in Zienkiewicz–Zhu), each triangle's share rounded down: at most
the exact value. The value rounded up is `(M.withStress rxx ryy rxy).eta2Par`. -/
def recDownPar (rxx ryy rxy : Nat → List (List Rat)) : Rat :=
  Par.sum (fun k => downBits (intTriZ ((M.withStress rxx ryy rxy).q k) (M.p k 0) (M.p k 1)
    (M.p k 2))) (List.range M.n)

end Mesh

end ElasTri

end Englib
