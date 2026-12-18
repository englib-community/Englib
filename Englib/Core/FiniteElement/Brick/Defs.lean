/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Three.Defs
public import Englib.Core.FiniteElement.Plate.Defs

/-!
# Error bounds for finite elements on a solid made of bricks (Prager–Synge in 3D): definitions

The definitions of `Englib.Core.FiniteElement.Brick` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Hypercircle3

open Poly3

/-- A finite element solution on a solid made of bricks, with its balanced flux. -/
structure Brick where
  /-- Coefficient of `−Δu` in brick `(i, j, k)` (conductivity, diffusion coefficient). -/
  a : Nat → Nat → Nat → Rat
  /-- Coefficient of `u` in brick `(i, j, k)` (absorption); `c ≥ 0`. -/
  c : Nat → Nat → Nat → Rat
  /-- The load in brick `(i, j, k)`, a polynomial in `x`, `y`, `z`. -/
  f : Nat → Nat → Nat → List (List (List Rat))
  /-- Number of bricks along `x`. -/
  N : Nat
  /-- Number of bricks along `y`. -/
  M : Nat
  /-- Number of bricks along `z`. -/
  K : Nat
  /-- Grid planes along `x`: `x 0 < x 1 < … < x N`. -/
  x : Nat → Rat
  /-- Grid planes along `y`. -/
  y : Nat → Rat
  /-- Grid planes along `z`. -/
  z : Nat → Rat
  /-- The finite element solution in brick `(i, j, k)`. -/
  uh : Nat → Nat → Nat → List (List (List Rat))
  /-- First part of the balanced flux in brick `(i, j, k)`. -/
  sx : Nat → Nat → Nat → List (List (List Rat))
  /-- Second part of the balanced flux. -/
  sy : Nat → Nat → Nat → List (List (List Rat))
  /-- Third part of the balanced flux. -/
  sz : Nat → Nat → Nat → List (List (List Rat))
  /-- The value of `u` on the held faces. -/
  g : List (List (List Rat))
  /-- Brick `(i, j, k)` is part of the solid. -/
  inside : Nat → Nat → Nat → Bool
  /-- The face on the plane `x = x i` of brick row `(j, k)` is insulated (otherwise held). It
  matters only where that face is on the boundary of the solid. -/
  insX : Nat → Nat → Nat → Bool
  /-- The face on the plane `y = y j` at `(i, k)` is insulated (otherwise held). -/
  insY : Nat → Nat → Nat → Bool
  /-- The face on the plane `z = z k` at `(i, j)` is insulated (otherwise held). -/
  insZ : Nat → Nat → Nat → Bool

/-- Two polynomials in two variables are the same. -/
def same2 (p q : List (List Rat)) : Bool := Poly2.isZero (Poly2.add p (Poly2.smul (-1) q))

namespace Brick

variable (P : Brick)

/-- Brick `(i, j, k)` has a neighbour in the solid across its face `x = x (i + 1)`. -/
def openXp (i j k : Nat) : Bool := decide (i + 1 < P.N) && P.inside (i + 1) j k

/-- … across its face `x = x i`. -/
def openXm (i j k : Nat) : Bool := decide (0 < i) && P.inside (i - 1) j k

/-- … across its face `y = y (j + 1)`. -/
def openYp (i j k : Nat) : Bool := decide (j + 1 < P.M) && P.inside i (j + 1) k

/-- … across its face `y = y j`. -/
def openYm (i j k : Nat) : Bool := decide (0 < j) && P.inside i (j - 1) k

/-- … across its face `z = z (k + 1)`. -/
def openZp (i j k : Nat) : Bool := decide (k + 1 < P.K) && P.inside i j (k + 1)

/-- … across its face `z = z k`. -/
def openZm (i j k : Nat) : Bool := decide (0 < k) && P.inside i j (k - 1)

/-- A face `x = t` on the boundary: no flow across it if insulated, `u_h = g` on it if held. -/
def bndX (ins : Bool) (uh sx : List (List (List Rat))) (t : Rat) : Bool :=
  (!ins || Poly2.isZero (atX sx t)) && (ins || same2 (atX uh t) (atX P.g t))

/-- A face `y = t` on the boundary. -/
def bndY (ins : Bool) (uh sy : List (List (List Rat))) (t : Rat) : Bool :=
  (!ins || Poly2.isZero (atY sy t)) && (ins || same2 (atY uh t) (atY P.g t))

/-- A face `z = t` on the boundary. -/
def bndZ (ins : Bool) (uh sz : List (List (List Rat))) (t : Rat) : Bool :=
  (!ins || Poly2.isZero (atZ sz t)) && (ins || same2 (atZ uh t) (atZ P.g t))

/-- The checks on brick `(i, j, k)`, if it is part of the solid: `a > 0`, `c ≥ 0`, balance,
continuity with the neighbours, and the faces on the boundary. -/
def cellOk (i j k : Nat) : Bool :=
  !P.inside i j k || (decide (0 < P.a i j k) && decide (0 ≤ P.c i j k) &&
  isZero (add (add (add (add (dx (P.sx i j k)) (dy (P.sy i j k))) (dz (P.sz i j k)))
    (P.f i j k)) (smul (-P.c i j k) (P.uh i j k))) &&
  (!P.openXp i j k ||
    same2 (atX (P.uh i j k) (P.x (i + 1))) (atX (P.uh (i + 1) j k) (P.x (i + 1))) &&
    same2 (atX (P.sx i j k) (P.x (i + 1))) (atX (P.sx (i + 1) j k) (P.x (i + 1)))) &&
  (P.openXp i j k || P.bndX (P.insX (i + 1) j k) (P.uh i j k) (P.sx i j k) (P.x (i + 1))) &&
  (P.openXm i j k || P.bndX (P.insX i j k) (P.uh i j k) (P.sx i j k) (P.x i)) &&
  (!P.openYp i j k ||
    same2 (atY (P.uh i j k) (P.y (j + 1))) (atY (P.uh i (j + 1) k) (P.y (j + 1))) &&
    same2 (atY (P.sy i j k) (P.y (j + 1))) (atY (P.sy i (j + 1) k) (P.y (j + 1)))) &&
  (P.openYp i j k || P.bndY (P.insY i (j + 1) k) (P.uh i j k) (P.sy i j k) (P.y (j + 1))) &&
  (P.openYm i j k || P.bndY (P.insY i j k) (P.uh i j k) (P.sy i j k) (P.y j)) &&
  (!P.openZp i j k ||
    same2 (atZ (P.uh i j k) (P.z (k + 1))) (atZ (P.uh i j (k + 1)) (P.z (k + 1))) &&
    same2 (atZ (P.sz i j k) (P.z (k + 1))) (atZ (P.sz i j (k + 1)) (P.z (k + 1)))) &&
  (P.openZp i j k || P.bndZ (P.insZ i j (k + 1)) (P.uh i j k) (P.sz i j k) (P.z (k + 1))) &&
  (P.openZm i j k || P.bndZ (P.insZ i j k) (P.uh i j k) (P.sz i j k) (P.z k)))

/-- All the checks: increasing grid planes, and every brick of the solid. -/
def ok : Bool :=
  (List.range P.N).all (fun i => decide (P.x i < P.x (i + 1))) &&
  (List.range P.M).all (fun j => decide (P.y j < P.y (j + 1))) &&
  (List.range P.K).all (fun k => decide (P.z k < P.z (k + 1))) &&
  (List.range P.N).all fun i => (List.range P.M).all fun j => (List.range P.K).all fun k =>
    P.cellOk i j k

/-- `|σ − a ∇u_h|² / a` in brick `(i, j, k)`. -/
def q (i j k : Nat) : List (List (List Rat)) :=
  let tx := add (P.sx i j k) (smul (-P.a i j k) (dx (P.uh i j k)))
  let ty := add (P.sy i j k) (smul (-P.a i j k) (dy (P.uh i j k)))
  let tz := add (P.sz i j k) (smul (-P.a i j k) (dz (P.uh i j k)))
  smul (1 / P.a i j k) (add (add (mul tx tx) (mul ty ty)) (mul tz tz))

/-- The bound `η² = Σ ∫ |σ − a ∇u_h|² / a` over the bricks of the solid.
Over `Rat`, the model's `eta2` (`eta2Q_eq`). -/
def eta2Q : Rat :=
  (List.ofFn fun i : Fin P.N => (List.ofFn fun j : Fin P.M => (List.ofFn fun k : Fin P.K =>
    if P.inside i j k then
      intBox (P.q i j k) (P.x i) (P.x (i + 1)) (P.y j) (P.y (j + 1)) (P.z k) (P.z (k + 1))
    else 0).sum).sum).sum

variable {P}

/-- The checks of one brick of the solid, by name. -/
structure CellParts (P : Brick) (i j k : Nat) : Prop where
  ha : 0 < P.a i j k
  hc : 0 ≤ P.c i j k
  hb : isZero (add (add (add (add (dx (P.sx i j k)) (dy (P.sy i j k))) (dz (P.sz i j k)))
    (P.f i j k)) (smul (-P.c i j k) (P.uh i j k))) = true
  xp : P.openXp i j k = true →
    same2 (atX (P.uh i j k) (P.x (i + 1))) (atX (P.uh (i + 1) j k) (P.x (i + 1))) = true ∧
    same2 (atX (P.sx i j k) (P.x (i + 1))) (atX (P.sx (i + 1) j k) (P.x (i + 1))) = true
  xpB : P.openXp i j k = false →
    P.bndX (P.insX (i + 1) j k) (P.uh i j k) (P.sx i j k) (P.x (i + 1)) = true
  xmB : P.openXm i j k = false → P.bndX (P.insX i j k) (P.uh i j k) (P.sx i j k) (P.x i) = true
  yp : P.openYp i j k = true →
    same2 (atY (P.uh i j k) (P.y (j + 1))) (atY (P.uh i (j + 1) k) (P.y (j + 1))) = true ∧
    same2 (atY (P.sy i j k) (P.y (j + 1))) (atY (P.sy i (j + 1) k) (P.y (j + 1))) = true
  ypB : P.openYp i j k = false →
    P.bndY (P.insY i (j + 1) k) (P.uh i j k) (P.sy i j k) (P.y (j + 1)) = true
  ymB : P.openYm i j k = false → P.bndY (P.insY i j k) (P.uh i j k) (P.sy i j k) (P.y j) = true
  zp : P.openZp i j k = true →
    same2 (atZ (P.uh i j k) (P.z (k + 1))) (atZ (P.uh i j (k + 1)) (P.z (k + 1))) = true ∧
    same2 (atZ (P.sz i j k) (P.z (k + 1))) (atZ (P.sz i j (k + 1)) (P.z (k + 1))) = true
  zpB : P.openZp i j k = false →
    P.bndZ (P.insZ i j (k + 1)) (P.uh i j k) (P.sz i j k) (P.z (k + 1)) = true
  zmB : P.openZm i j k = false → P.bndZ (P.insZ i j k) (P.uh i j k) (P.sz i j k) (P.z k) = true

end Brick

end Hypercircle3

end Englib

