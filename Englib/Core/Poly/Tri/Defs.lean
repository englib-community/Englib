/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Two.Defs

/-!
# Polynomials on triangles: values along a side and exact integrals: definitions

The definitions of `Englib.Core.Poly.Tri` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace PolyTri

/-- The polynomial `q (a + b t)`, as a polynomial in `t`. -/
def compLin (a b : Rat) : List Rat → List Rat
  | [] => []
  | c :: q => Poly.add [c] (Poly.mul [a, b] (compLin a b q))

/-- The polynomial in `t` giving the values of `p` at `P + t (Q − P)`: along the side from `P`
(at `t = 0`) to `Q` (at `t = 1`). -/
def onSide (P Q : Rat × Rat) : List (List Rat) → List Rat
  | [] => []
  | q :: p => Poly.add (compLin P.2 (Q.2 - P.2) q) (Poly.mul [P.1, Q.1 - P.1] (onSide P Q p))

/-- Each row integrated in `y`: `∂/∂y (antiY p) = p`. -/
def antiY (p : List (List Rat)) : List (List Rat) := p.map Poly.anti

/-- The integral over the triangle with corners `P0`, `P1`, `P2` (counterclockwise), computed
with fractions: a sum over the three sides. -/
def intTri (p : List (List Rat)) (P0 P1 P2 : Rat × Rat) : Rat :=
  -((P1.1 - P0.1) * Poly.integralQ (onSide P0 P1 (antiY p)) 0 1) -
    (P2.1 - P1.1) * Poly.integralQ (onSide P1 P2 (antiY p)) 0 1 -
    (P0.1 - P2.1) * Poly.integralQ (onSide P2 P0 (antiY p)) 0 1

/-! ### The same integral with integers

`intTriZ` clears every denominator once, works with integers and divides once at the end; it always
equals `intTri` (`intTriZ_eq`) and is several times faster on the fractions of a mesh. -/

/-- Sum of two polynomials with integer coefficients. -/
def addZ : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addZ p q

/-- The polynomial `b r + (a + b t) q(t)`, for the polynomial `q`. -/
def mulLinZ (a b : Int) (r : Int) : List Int → List Int
  | [] => [b * r]
  | c :: q => (a * c + b * r) :: mulLinZ a b c q

/-- The polynomial `q (a + b t)`, as a polynomial in `t`. -/
def compLinZ (a b : Int) : List Int → List Int
  | [] => []
  | c :: q => addZ [c] (mulLinZ a b 0 (compLinZ a b q))

/-- `onSide` with integers: the values of `p` at `(a + u t, b + v t)`. -/
def onSideZ (a b u v : Int) : List (List Int) → List Int
  | [] => []
  | q :: p => addZ (compLinZ b v q) (mulLinZ a u 0 (onSideZ a b u v p))

/-- The coefficients `cⱼ / (j + 1)` of a row, from `j` on, times `K d ^ (e - (j + 1))`. -/
def rowZ (K d e : Nat) : Nat → List Rat → List Int
  | _, [] => []
  | j, c :: q => c.num * ((K / (c.den * (j + 1)) * d ^ (e - (j + 1)) : Nat) : Int) ::
      rowZ K d e (j + 1) q

/-- Whether the divisions and powers in `rowZ` are exact. -/
def rowOk (K e : Nat) : Nat → List Rat → Bool
  | _, [] => true
  | j, c :: q => K % (c.den * (j + 1)) == 0 && decide (j + 1 ≤ e) && rowOk K e (j + 1) q

/-- `antiY p` at `(x / d, y / d)`, times `K d ^ e`, with integer coefficients in `x` and `y`. -/
def rowsZ (K d : Nat) : Nat → List (List Rat) → List (List Int)
  | _, [] => []
  | e, q :: p => (0 :: rowZ K d e 0 q) :: rowsZ K d (e - 1) p

/-- Whether every step of `rowsZ` is exact. -/
def rowsOk (K : Nat) : Nat → List (List Rat) → Bool
  | _, [] => true
  | e, q :: p => decide (1 ≤ e) && rowOk K e 0 q && rowsOk K (e - 1) p

/-- `L` times the integral of `t ^ m q(t)` from 0 to 1. -/
def intZ (L : Nat) : Nat → List Int → Int
  | _, [] => 0
  | m, b :: q => b * ((L / (m + 1) : Nat) : Int) + intZ L (m + 1) q

/-- Whether the divisions in `intZ` are exact. -/
def intOk (L : Nat) : Nat → List Int → Bool
  | _, [] => true
  | m, _ :: q => L % (m + 1) == 0 && intOk L (m + 1) q

/-- The fraction `x` times `d`, when that is an integer. -/
def timesZ (d : Nat) (x : Rat) : Int := x.num * ((d / x.den : Nat) : Int)

/-- `intTri` computed with integers. The conditions hold for the numbers chosen here; were one to
fail, `intTri` itself would be used. -/
def intTriZ (p : List (List Rat)) (P0 P1 P2 : Rat × Rat) : Rat :=
  let d := [P0.1, P0.2, P1.1, P1.2, P2.1, P2.2].foldl (fun d x => Nat.lcm d x.den) 1
  let N := (p.foldl (fun (r : Nat × Nat) q => (r.1 + 1, max r.2 (r.1 + max q.length 1))) (0, 0)).2
  let L := (List.range (N + 1)).foldl (fun l m => Nat.lcm l (m + 1)) 1
  let K := p.foldl (fun k q => q.foldl (fun k c => Nat.lcm k c.den) k) 1 * L
  let A := rowsZ K d N p
  let x0 := timesZ d P0.1
  let y0 := timesZ d P0.2
  let x1 := timesZ d P1.1
  let y1 := timesZ d P1.2
  let x2 := timesZ d P2.1
  let y2 := timesZ d P2.2
  let s0 := onSideZ x0 y0 (x1 - x0) (y1 - y0) A
  let s1 := onSideZ x1 y1 (x2 - x1) (y2 - y1) A
  let s2 := onSideZ x2 y2 (x0 - x2) (y0 - y2) A
  if decide (0 < d) && decide (0 < K) && decide (0 < L) && rowsOk K N p &&
      [P0.1, P0.2, P1.1, P1.2, P2.1, P2.2].all (fun x => d % x.den == 0) &&
      intOk L 0 s0 && intOk L 0 s1 && intOk L 0 s2 then
    ((-((x1 - x0) * intZ L 0 s0) - (x2 - x1) * intZ L 0 s1 - (x0 - x2) * intZ L 0 s2 : Int) : Rat) /
      ((K * d ^ N * L * d : Nat) : Rat)
  else intTri p P0 P1 P2

end PolyTri

end Englib

