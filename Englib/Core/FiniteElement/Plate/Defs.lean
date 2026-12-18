/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Two.Defs

/-!
# Error bounds for finite elements on a rectangular plate (Prager–Synge in 2D): definitions

The definitions of `Englib.Core.FiniteElement.Plate` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

namespace Hypercircle2

open Poly2

/-- The model `−a Δu + c u = f`, the edge conditions, the grid, the finite element solution `uh`
and the balanced flux `(sx, sy)`, one polynomial (in `x` and `y`) per cell `(i, j)`. The
constants `a`, `c` and the load `f` are given per cell, so a plate can be made of several
materials. -/
structure Plate where
  /-- Coefficient of `−Δu` on cell `(i, j)` (conductivity, diffusion coefficient, tension). -/
  a : Nat → Nat → Rat
  /-- The load on cell `(i, j)`, as a polynomial in `x` and `y`. -/
  f : Nat → Nat → List (List Rat)
  /-- Number of cells along `x`. -/
  N : Nat
  /-- Number of cells along `y`. -/
  M : Nat
  /-- Grid lines along `x`: `x 0 < x 1 < … < x N`. -/
  x : Nat → Rat
  /-- Grid lines along `y`. -/
  y : Nat → Rat
  /-- The finite element solution on cell `(i, j)`. -/
  uh : Nat → Nat → List (List Rat)
  /-- First part of the balanced flux on cell `(i, j)`. -/
  sx : Nat → Nat → List (List Rat)
  /-- Second part of the balanced flux on cell `(i, j)`. -/
  sy : Nat → Nat → List (List Rat)
  /-- The value of `u` on the held edges, a polynomial in `x` and `y`. -/
  g : List (List Rat)
  /-- Cell `(i, j)` is part of the plate. Cells left out make holes, notches or an L shape. -/
  inside : Nat → Nat → Bool
  /-- The side on the line `x = x i` in row `j` is insulated (otherwise held). It matters only
  where that side is on the boundary of the plate. -/
  insX : Nat → Nat → Bool
  /-- The side on the line `y = y j` in column `i` is insulated (otherwise held). It matters only
  where that side is on the boundary of the plate. -/
  insY : Nat → Nat → Bool
  /-- Coefficient of `u` on cell `(i, j)` (absorption, heat loss through the faces, elastic
  support); `c ≥ 0`. -/
  c : Nat → Nat → Rat

/-- Every coefficient of a polynomial in one variable is 0. -/
def zero1 (q : List Rat) : Bool := q.all (· == 0)

/-- Two polynomials in one variable are the same. -/
def same1 (q r : List Rat) : Bool := zero1 (Poly.add q (Poly.smul (-1) r))

namespace Plate

variable (P : Plate)

/-- Cell `(i, j)` has a neighbour in the plate across its right side. -/
def openR (i j : Nat) : Bool := decide (i + 1 < P.N) && P.inside (i + 1) j

/-- Cell `(i, j)` has a neighbour in the plate across its left side. -/
def openL (i j : Nat) : Bool := decide (0 < i) && P.inside (i - 1) j

/-- Cell `(i, j)` has a neighbour in the plate across its top side. -/
def openT (i j : Nat) : Bool := decide (j + 1 < P.M) && P.inside i (j + 1)

/-- Cell `(i, j)` has a neighbour in the plate across its bottom side. -/
def openB (i j : Nat) : Bool := decide (0 < j) && P.inside i (j - 1)

/-- A side `y = c` on the boundary of the plate: no flow across it if insulated, `u_h = g` on
it if held. -/
def bndY (ins : Bool) (uh sy : List (List Rat)) (c : Rat) : Bool :=
  (!ins || zero1 (atY sy c)) && (ins || same1 (atY uh c) (atY P.g c))

/-- A side `x = c` on the boundary of the plate: no flow across it if insulated, `u_h = g` on
it if held. -/
def bndX (ins : Bool) (uh sx : List (List Rat)) (c : Rat) : Bool :=
  (!ins || zero1 (atX sx c)) && (ins || same1 (atX uh c) (atX P.g c))

/-- The checks on cell `(i, j)`, if it is part of the plate: `a > 0`, `c ≥ 0`, balance,
continuity with the neighbours in the plate, and the sides on the boundary (`u_h = g` on held
ones, no flow across insulated ones). -/
def cellOk (i j : Nat) : Bool :=
  !P.inside i j || (decide (0 < P.a i j) && decide (0 ≤ P.c i j) &&
  isZero (add (add (add (dx (P.sx i j)) (dy (P.sy i j))) (P.f i j)) (smul (-P.c i j) (P.uh i j))) &&
  (!P.openT i j ||
    same1 (atY (P.uh i j) (P.y (j + 1))) (atY (P.uh i (j + 1)) (P.y (j + 1))) &&
    same1 (atY (P.sy i j) (P.y (j + 1))) (atY (P.sy i (j + 1)) (P.y (j + 1)))) &&
  (P.openT i j || P.bndY (P.insY i (j + 1)) (P.uh i j) (P.sy i j) (P.y (j + 1))) &&
  (!P.openR i j ||
    same1 (atX (P.uh i j) (P.x (i + 1))) (atX (P.uh (i + 1) j) (P.x (i + 1))) &&
    same1 (atX (P.sx i j) (P.x (i + 1))) (atX (P.sx (i + 1) j) (P.x (i + 1)))) &&
  (P.openR i j || P.bndX (P.insX (i + 1) j) (P.uh i j) (P.sx i j) (P.x (i + 1))) &&
  (P.openB i j || P.bndY (P.insY i j) (P.uh i j) (P.sy i j) (P.y j)) &&
  (P.openL i j || P.bndX (P.insX i j) (P.uh i j) (P.sx i j) (P.x i)))

/-- All the checks: increasing grid lines, and every cell of the plate. -/
def ok : Bool :=
  (List.range P.N).all (fun i => decide (P.x i < P.x (i + 1))) &&
  (List.range P.M).all (fun j => decide (P.y j < P.y (j + 1))) &&
  (List.range P.N).all fun i => (List.range P.M).all fun j => P.cellOk i j

/-- The mismatch `σ − a ∇u_h` on cell `(i, j)`, first part. -/
def tx (i j : Nat) : List (List Rat) := add (P.sx i j) (smul (-P.a i j) (dx (P.uh i j)))

/-- The mismatch `σ − a ∇u_h` on cell `(i, j)`, second part. -/
def ty (i j : Nat) : List (List Rat) := add (P.sy i j) (smul (-P.a i j) (dy (P.uh i j)))

/-- `|σ − a ∇u_h|² / a` on cell `(i, j)`. -/
def q (i j : Nat) : List (List Rat) :=
  smul (1 / P.a i j) (add (mul (P.tx i j) (P.tx i j)) (mul (P.ty i j) (P.ty i j)))

/-- The bound `η² = Σ ∫ |σ − a ∇u_h|² / a` over the cells of the plate.
Over `Rat`, the model's `eta2` (`eta2Q_eq`). -/
def eta2Q : Rat :=
  (List.ofFn fun i : Fin P.N => (List.ofFn fun j : Fin P.M =>
    if P.inside i j then intRect (P.q i j) (P.x i) (P.x (i + 1)) (P.y j) (P.y (j + 1))
    else 0).sum).sum

variable {P}

variable (P)

end Plate

end Hypercircle2

end Englib

