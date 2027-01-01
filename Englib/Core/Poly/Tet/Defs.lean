/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Three.Defs
public import Englib.Core.Poly.Tri.Defs

/-!
# Polynomials on tetrahedra: values on a face and exact integrals: definitions

The definitions of `Englib.Core.Poly.Tet` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace PolyTet

/-- The polynomial `q (l)`, for a polynomial `l` in two variables. -/
def sub1 (l : List (List Rat)) : List Rat → List (List Rat)
  | [] => []
  | c :: q => Poly2.add [[c]] (Poly2.mul l (sub1 l q))

/-- The polynomial `q (l, m)`, for polynomials `l` and `m` in two variables. -/
def sub2 (l m : List (List Rat)) : List (List Rat) → List (List Rat)
  | [] => []
  | r :: q => Poly2.add (sub1 m r) (Poly2.mul l (sub2 l m q))

/-- The polynomial `p (k, l, m)`, for polynomials `k`, `l` and `m` in two variables. -/
def sub3 (k l m : List (List Rat)) : List (List (List Rat)) → List (List Rat)
  | [] => []
  | r :: p => Poly2.add (sub2 l m r) (Poly2.mul k (sub3 k l m p))

/-- The polynomial `a + s (b − a) + t (c − a)` in `s` and `t`. -/
def lin (a b c : Rat) : List (List Rat) := [[a, c - a], [b - a]]

/-- The coefficient of `xⁱ yʲ zᵏ` in `p`. -/
def coef (p : List (List (List Rat))) (i j k : Nat) : Rat := ((p.getD i []).getD j []).getD k 0

/-- Every coefficient of a polynomial in one variable is 0. -/
def zero1 (q : List Rat) : Bool := q.all (· == 0)

/-- `p` is `c + a₁ x + a₂ y + a₃ z`: every other coefficient is 0. -/
def isLin (p : List (List (List Rat))) : Bool :=
  zero1 (((p.getD 0 []).getD 0 []).drop 2) && zero1 (((p.getD 0 []).getD 1 []).drop 1) &&
    Poly2.isZero ((p.getD 0 []).drop 2) && zero1 (((p.getD 1 []).getD 0 []).drop 1) &&
    Poly2.isZero ((p.getD 1 []).drop 1) && Poly3.isZero (p.drop 2)

/-- The value at `z` of `p`, when `isLin p`. -/
def valLin (p : List (List (List Rat))) (z : Rat × Rat × Rat) : Rat :=
  coef p 0 0 0 + z.1 * coef p 1 0 0 + z.2.1 * coef p 0 1 0 + z.2.2 * coef p 0 0 1

/-- `p` has degree 2 at most: every other coefficient is 0. -/
def isQuad (p : List (List (List Rat))) : Bool :=
  let a := p.getD 0 []
  let b := p.getD 1 []
  let c := p.getD 2 []
  zero1 ((a.getD 0 []).drop 3) && zero1 ((a.getD 1 []).drop 2) && zero1 ((a.getD 2 []).drop 1) &&
    Poly2.isZero (a.drop 3) && zero1 ((b.getD 0 []).drop 2) && zero1 ((b.getD 1 []).drop 1) &&
    Poly2.isZero (b.drop 2) && zero1 ((c.getD 0 []).drop 1) && Poly2.isZero (c.drop 1) &&
    Poly3.isZero (p.drop 3)

/-- The value at `z` of `p`, when `isQuad p`. -/
def valQuad (p : List (List (List Rat))) (z : Rat × Rat × Rat) : Rat :=
  coef p 0 0 0 + z.1 * (coef p 1 0 0 + z.1 * coef p 2 0 0 + z.2.1 * coef p 1 1 0 +
    z.2.2 * coef p 1 0 1) + z.2.1 * (coef p 0 1 0 + z.2.1 * coef p 0 2 0 +
      z.2.2 * coef p 0 1 1) + z.2.2 * (coef p 0 0 1 + z.2.2 * coef p 0 0 2)

/-- The point half way between `P` and `Q`. -/
def half (P Q : Rat × Rat × Rat) : Rat × Rat × Rat :=
  ((P.1 + Q.1) / 2, (P.2.1 + Q.2.1) / 2, (P.2.2 + Q.2.2) / 2)

/-- The polynomial of degree 2 in `s` and `t` with values `a`, `b`, `c` at the corners `(0, 0)`,
`(1, 0)`, `(0, 1)` of the reference triangle, and `ab`, `ac`, `bc` half way between them. -/
def quadOn (a b c ab ac bc : Rat) : List (List Rat) :=
  [[a, 4 * ac - 3 * a - c, 2 * (a + c) - 4 * ac],
    [4 * ab - 3 * a - b, 4 * (a - ab - ac + bc)], [2 * (a + b) - 4 * ab]]

/-- The polynomial in `s` and `t` giving the values of `p` at `P + s (Q − P) + t (R − P)`: on the
face with corners `P`, `Q`, `R`. When `p` has degree 1 at most, from its values at the corners; when
it has degree 2, from these and its values half way between them. -/
def onFace (P Q R : Rat × Rat × Rat) (p : List (List (List Rat))) : List (List Rat) :=
  if isLin p then lin (valLin p P) (valLin p Q) (valLin p R)
  else if isQuad p then
    quadOn (valQuad p P) (valQuad p Q) (valQuad p R) (valQuad p (half P Q)) (valQuad p (half P R))
      (valQuad p (half Q R))
  else sub3 (lin P.1 Q.1 R.1) (lin P.2.1 Q.2.1 R.2.1) (lin P.2.2 Q.2.2 R.2.2) p

/-- Each part integrated in `z`: `∂/∂z (antiZ p) = p`. -/
def antiZ (p : List (List (List Rat))) : List (List (List Rat)) := p.map PolyTri.antiY

/-- The integral of a polynomial in `s` and `t` over the reference triangle `0 ≤ s`, `0 ≤ t`,
`s + t ≤ 1`. -/
def intRef (q : List (List Rat)) : Rat := PolyTri.intTriZ q (0, 0) (1, 0) (0, 1)

/-- The part along `z` of the vector product `(Q − P) × (R − P)`. -/
def crossZ (P Q R : Rat × Rat × Rat) : Rat :=
  (Q.1 - P.1) * (R.2.1 - P.2.1) - (Q.2.1 - P.2.1) * (R.1 - P.1)

/-- The integral over the tetrahedron with the given corners (with `J > 0`), computed with
fractions: a sum over the four faces. -/
def intTet (p : List (List (List Rat))) (P0 P1 P2 P3 : Rat × Rat × Rat) : Rat :=
  let A := antiZ p
  let part (P Q R : Rat × Rat × Rat) : Rat := crossZ P Q R * intRef (onFace P Q R A)
  part P1 P2 P3 + part P0 P3 P2 + part P0 P1 P3 + part P0 P2 P1

/-- Six times the signed volume of the tetrahedron with the given corners. -/
def sixVol (P0 P1 P2 P3 : Rat × Rat × Rat) : Rat :=
  let a := (P1.1 - P0.1, P1.2.1 - P0.2.1, P1.2.2 - P0.2.2)
  let b := (P2.1 - P0.1, P2.2.1 - P0.2.1, P2.2.2 - P0.2.2)
  let c := (P3.1 - P0.1, P3.2.1 - P0.2.1, P3.2.2 - P0.2.2)
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) + a.2.1 * (b.2.2 * c.1 - b.1 * c.2.2) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- The values of a polynomial of degree 2 at the corners of a tetrahedron, and half way between
them. -/
structure Ten where
  /-- At corner 0. -/
  a : Rat
  /-- At corner 1. -/
  b : Rat
  /-- At corner 2. -/
  c : Rat
  /-- At corner 3. -/
  d : Rat
  /-- Between corners 0 and 1. -/
  ab : Rat
  /-- Between corners 0 and 2. -/
  ac : Rat
  /-- Between corners 0 and 3. -/
  ad : Rat
  /-- Between corners 1 and 2. -/
  bc : Rat
  /-- Between corners 1 and 3. -/
  bd : Rat
  /-- Between corners 2 and 3. -/
  cd : Rat

/-- The ten values of `p`. -/
def ten (p : List (List (List Rat))) (P0 P1 P2 P3 : Rat × Rat × Rat) : Ten :=
  { a := valQuad p P0, b := valQuad p P1, c := valQuad p P2, d := valQuad p P3,
    ab := valQuad p (half P0 P1), ac := valQuad p (half P0 P2), ad := valQuad p (half P0 P3),
    bc := valQuad p (half P1 P2), bd := valQuad p (half P1 P3), cd := valQuad p (half P2 P3) }

/-- The integral over the reference tetrahedron of the product of two polynomials of degree 2, from
their ten values, times 2520. -/
def Ten.mul (p r : Ten) : Rat :=
  let pa := p.ab + p.ac + p.ad
  let pb := p.ab + p.bc + p.bd
  let pc := p.ac + p.bc + p.cd
  let pd := p.ad + p.bd + p.cd
  let ra := r.ab + r.ac + r.ad
  let rb := r.ab + r.bc + r.bd
  let rc := r.ac + r.bc + r.cd
  let rd := r.ad + r.bd + r.cd
  let pC := p.a + p.b + p.c + p.d
  let rC := r.a + r.b + r.c + r.d
  let pS := pa + p.bc + p.bd + p.cd
  let rS := ra + r.bc + r.bd + r.cd
  5 * (p.a * r.a + p.b * r.b + p.c * r.c + p.d * r.d) + pC * rC - 6 * (pC * rS + rC * pS) +
    2 * (p.a * ra + p.b * rb + p.c * rc + p.d * rd + r.a * pa + r.b * pb + r.c * pc + r.d * pd) +
    8 * (pS * rS + pa * ra + pb * rb + pc * rc + pd * rd + p.ab * r.ab + p.ac * r.ac +
      p.ad * r.ad + p.bc * r.bc + p.bd * r.bd + p.cd * r.cd)

/-- The integral of the product `p r` over the tetrahedron with the given corners (with `J > 0`).
When both have degree 1 at most, from their values `pᵢ`, `rᵢ` at the corners:
`J / 120 (Σ pᵢ rᵢ + Σ pᵢ · Σ rᵢ)`. When both have degree 2 at most, from their ten values. -/
def intMul (p r : List (List (List Rat))) (P0 P1 P2 P3 : Rat × Rat × Rat) : Rat :=
  if isLin p && isLin r then
    let p0 := valLin p P0
    let p1 := valLin p P1
    let p2 := valLin p P2
    let p3 := valLin p P3
    let r0 := valLin r P0
    let r1 := valLin r P1
    let r2 := valLin r P2
    let r3 := valLin r P3
    sixVol P0 P1 P2 P3 / 120 * (p0 * r0 + p1 * r1 + p2 * r2 + p3 * r3 +
      (p0 + p1 + p2 + p3) * (r0 + r1 + r2 + r3))
  else if isQuad p && isQuad r then
    sixVol P0 P1 P2 P3 / 2520 * (ten p P0 P1 P2 P3).mul (ten r P0 P1 P2 P3)
  else intTet (Poly3.mul p r) P0 P1 P2 P3

end PolyTet

end Englib
