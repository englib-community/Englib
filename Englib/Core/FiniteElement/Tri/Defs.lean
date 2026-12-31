/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Tri.Defs
public import Englib.Core.Parallel.Defs

/-!
# A proved bound on the error of finite elements on a triangle mesh (Prager–Synge): definitions

The definitions of `Englib.Core.FiniteElement.Tri` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace HyperTri

/-- The next corner of a triangle: `0 → 1 → 2 → 0`. Side `i` goes from corner `i` to corner
`nx i`. -/
def nx (i : Nat) : Nat := if i = 2 then 0 else i + 1

/-- A finite element result on a mesh of `n` triangles. Triangle `k` has corners `p k 0`,
`p k 1`, `p k 2` (counterclockwise). Its side `i` (from corner `i` to corner `nx i`) is of kind
`0` (shared with side `(nbr k i).2` of triangle `(nbr k i).1`), `1` (insulated) or `2` (fixed). -/
structure Mesh where
  /-- Number of triangles. -/
  n : Nat
  /-- Corner `i` of triangle `k`. -/
  p : Nat → Nat → Rat × Rat
  /-- Coefficient `a` (for example a conductivity or diffusion coefficient), per triangle. -/
  a : Nat → Rat
  /-- Coefficient `c` (for example an absorption), per triangle. -/
  c : Nat → Rat
  /-- Source `f`, a polynomial per triangle. -/
  f : Nat → List (List Rat)
  /-- The approximate solution `u_h`, a polynomial per triangle. -/
  uh : Nat → List (List Rat)
  /-- The balanced flux `σ`, part along `x`, a polynomial per triangle. -/
  sx : Nat → List (List Rat)
  /-- The balanced flux `σ`, part along `y`, a polynomial per triangle. -/
  sy : Nat → List (List Rat)
  /-- The value `g` on the fixed sides. -/
  g : List (List Rat)
  /-- The other side, for a shared side: (triangle, side). -/
  nbr : Nat → Nat → Nat × Nat
  /-- Kind of side: 0 shared, 1 insulated, 2 fixed. -/
  kind : Nat → Nat → Nat
  /-- A load on the slope, part along `x`, per triangle (usually 0): the model becomes
  `−div (a ∇u − F) + c u = f`, with `F = (fx, fy)`. It is used to bound averages of the slope. -/
  fx : Nat → List (List Rat)
  /-- A load on the slope, part along `y`, per triangle (usually 0). -/
  fy : Nat → List (List Rat)

namespace Mesh

variable (M : Mesh)

/-- Twice the signed area of a triangle, with fractions. -/
def Jq (P0 P1 P2 : Rat × Rat) : Rat := (P1.1 - P0.1) * (P2.2 - P0.2) - (P2.1 - P0.1) * (P1.2 - P0.2)

/-- Every coefficient of a polynomial in one variable is 0. -/
def z1 (q : List Rat) : Bool := q.all (· == 0)

/-- How many significant bits each triangle's share of `eta2` keeps in `eta2Up`. -/
def etaBits : Nat := 64

/-- `x` rounded up to a multiple of a power of two, keeping about `etaBits` significant bits:
a short fraction at least `x`. Any power of two would be sound (`le_upBits`); this one keeps the
relative excess below about `2 ^ (-etaBits)`. -/
def upBits (x : Rat) : Rat :=
  let s : Rat := 2 ^ (etaBits + x.den.log2 - x.num.natAbs.log2)
  ((-(-(x * s)).floor) : Rat) / s

/-- `x` rounded down to a short fraction (`upBits` of `−x`, negated): at most `x`. -/
def downBits (x : Rat) : Rat := -upBits (-x)

open Poly2 PolyTri

/-- Difference of two polynomials. -/
def sub2 (p r : List (List Rat)) : List (List Rat) := add p (smul (-1) r)

/-- The flow of `(sx, sy)` across the side from `P` to `Q`, per unit of `t`:
`sx (Q.2 − P.2) − sy (Q.1 − P.1)` at `P + t (Q − P)`, as a polynomial in `t`. -/
def flux (P Q : Rat × Rat) (sx sy : List (List Rat)) : List Rat :=
  Poly.add (Poly.smul (Q.2 - P.2) (onSide P Q sx)) (Poly.smul (-(Q.1 - P.1)) (onSide P Q sy))

/-- The flux minus the load on the slope, `ρ = σ − F`, part along `x`: what must balance and
flow continuously. -/
def rx (k : Nat) : List (List Rat) := sub2 (M.sx k) (M.fx k)

/-- `ρ = σ − F`, part along `y`. -/
def ry (k : Nat) : List (List Rat) := sub2 (M.sy k) (M.fy k)

/-- The checks on side `i` of triangle `k`, by kind. -/
def sideOk (k i : Nat) : Bool :=
  let P := M.p k i
  let Q := M.p k (nx i)
  if M.kind k i = 0 then
    let k' := (M.nbr k i).1
    let i' := (M.nbr k i).2
    decide (k' < M.n) && decide (i' < 3) && decide (M.nbr k' i' = (k, i)) &&
      decide (M.kind k' i' = 0) && decide (M.p k' i' = Q) && decide (M.p k' (nx i') = P) &&
      z1 (onSide P Q (sub2 (M.uh k) (M.uh k'))) &&
      z1 (flux P Q (sub2 (M.rx k) (M.rx k')) (sub2 (M.ry k) (M.ry k')))
  else if M.kind k i = 1 then z1 (flux P Q (M.rx k) (M.ry k))
  else if M.kind k i = 2 then z1 (onSide P Q (sub2 (M.uh k) M.g))
  else false

/-- Balance on triangle `k`: `f + div σ − c u_h`, which must be 0. -/
def bal (k : Nat) : List (List Rat) :=
  add (add (M.f k) (add (dx (M.rx k)) (dy (M.ry k)))) (smul (-M.c k) (M.uh k))

/-- The checks on triangle `k`. -/
def triOk (k : Nat) : Bool :=
  decide (0 < Jq (M.p k 0) (M.p k 1) (M.p k 2)) && decide (0 < M.a k) && decide (0 ≤ M.c k) &&
    isZero (M.bal k) && M.sideOk k 0 && M.sideOk k 1 && M.sideOk k 2

/-- All the checks. -/
def ok : Bool := (List.range M.n).all M.triOk

/-- `ok` checked on several cores (`Par.all`): the same answer (`okPar_eq`). -/
def okPar : Bool := Par.all M.triOk (List.range M.n)

/-- The mismatch `σ − a ∇u_h` on triangle `k`, part along `x`. -/
def tx (k : Nat) : List (List Rat) := sub2 (M.sx k) (smul (M.a k) (dx (M.uh k)))

/-- The mismatch `σ − a ∇u_h` on triangle `k`, part along `y`. -/
def ty (k : Nat) : List (List Rat) := sub2 (M.sy k) (smul (M.a k) (dy (M.uh k)))

/-- `|σ − a ∇u_h|² / a` on triangle `k`. -/
def q (k : Nat) : List (List Rat) :=
  smul (1 / M.a k) (add (mul (M.tx k) (M.tx k)) (mul (M.ty k) (M.ty k)))

/-- `eta2` with each triangle's share rounded up by `upBits`, summed on several cores
(`Par.sum`). The model proves it equals `eta2Up` (`eta2Par_eq`), which is at least `eta2`. -/
def eta2Par : Rat :=
  Par.sum (fun k => upBits (intTriZ (M.q k) (M.p k 0) (M.p k 1) (M.p k 2))) (List.range M.n)

end Mesh

end HyperTri

end Englib

