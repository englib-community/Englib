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

end Mesh

namespace Sol

end Sol

end HyperTri

end Englib
