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

end PolyTri

end Englib

