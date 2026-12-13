/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Three
public import Englib.Core.FiniteElement.DivBox
public import Englib.Core.FiniteElement.Plate

/-!
# Error bounds for finite elements on a solid made of bricks (Prager–Synge in 3D)

The model: `−a (∂²u/∂x² + ∂²u/∂y² + ∂²u/∂z²) + c u = f(x, y, z)` in a solid. Uses: steady heat in a
block with a heat source, one-group neutron diffusion in a reactor core, the pressure in a
porous medium. Here `a > 0` and `c ≥ 0` are numbers and `f` is a polynomial; all three can change
from brick to brick, so the solid can be made of several materials.

The solid is a set of bricks (cells) of a grid `[xᵢ, xᵢ₊₁] × [yⱼ, yⱼ₊₁] × [zₖ, zₖ₊₁]`: a whole box,
an L-shaped beam, a block with a channel through it (`Brick.inside`). Each face of a brick on the
boundary of the solid is either **held** (`u = g`, a given polynomial) or **insulated** (nothing
flows across it), on its own (`Brick.insX`, `Brick.insY`, `Brick.insZ`).

A finite element program gives its solution `u_h` as one polynomial per brick, and the producer
gives a **balanced flux** `σ = (σx, σy, σz)`, three polynomials per brick. The checker tests, with
exact fractions:

1. `u_h` is continuous across every inner face and equals `g` on the held faces.
2. `σ` balances the load in every brick: `∂σx/∂x + ∂σy/∂y + ∂σz/∂z = c u_h − f`.
3. The flow of `σ` across each inner face is the same on both sides, and is 0 across the
   insulated faces.

Then for **every** exact solution `u`, the energy of the error is at most
`η² = Σ ∫ |σ − a ∇u_h|² / a` over the bricks (Prager and Synge, 1947):
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ η²`.

## Main definitions

* `Hypercircle3.Brick`: the model, the grid, `u_h` and `σ`; `Brick.ok`: the checks above.
* `Brick.eta2`: the bound `η²`, computed with fractions.
* `Brick.Sol`: `u` is an exact solution, given brick by brick.

## Main statements

* `Brick.Sol.energy_le`: **the energy of the error is at most `η²`**.

## Implementation notes

The exact solution is given brick by brick. Inside each brick it has continuous second
derivatives and meets the equation. It is continuous up to the brick's faces, and so is its
slope, except on the twelve edges. There the slope may grow without limit, but no faster than
`C W(y) W(z)` for `∂u/∂x` (and alike for the others), where
`W(t) = 1 + (t − t₀)^(−β) + (t₁ − t)^(−β)` and `β < 1`. A slope that grows like `ρ^(−β)`, with `ρ`
the distance to an edge or a corner of the brick, has such a bound. This is what real solutions
do along a re-entrant edge (the inner edge of an L-shaped beam), at a re-entrant corner, or where
a face changes from held to insulated. Neighbouring bricks have the same value and the same flow
`a ∂u/∂n` on their shared face.

What is not covered: a point where the slope blows up faster than this, for example inside a
brick; a bound at each point.

## Summary

- Contents: finite element error on a solid made of bricks
- Results: **the energy of the error of every exact solution is at most `η²`**, also when the slope
  blows up along edges
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace Englib

namespace Hypercircle3

open Poly3

/-- The unit vector along `x`. -/
abbrev ex' : ℝ × ℝ × ℝ := Div3.ux

/-- The unit vector along `y`. -/
abbrev ey' : ℝ × ℝ × ℝ := Div3.uy

/-- The unit vector along `z`. -/
abbrev ez' : ℝ × ℝ × ℝ := Div3.uz

/-- A finite element solution on a solid made of bricks, with its balanced flux. -/
structure Brick where
  /-- Coefficient of `−Δu` in brick `(i, j, k)` (conductivity, diffusion coefficient). -/
  a : ℕ → ℕ → ℕ → ℚ
  /-- Coefficient of `u` in brick `(i, j, k)` (absorption); `c ≥ 0`. -/
  c : ℕ → ℕ → ℕ → ℚ
  /-- The load in brick `(i, j, k)`, a polynomial in `x`, `y`, `z`. -/
  f : ℕ → ℕ → ℕ → List (List (List ℚ))
  /-- Number of bricks along `x`. -/
  N : ℕ
  /-- Number of bricks along `y`. -/
  M : ℕ
  /-- Number of bricks along `z`. -/
  K : ℕ
  /-- Grid planes along `x`: `x 0 < x 1 < … < x N`. -/
  x : ℕ → ℚ
  /-- Grid planes along `y`. -/
  y : ℕ → ℚ
  /-- Grid planes along `z`. -/
  z : ℕ → ℚ
  /-- The finite element solution in brick `(i, j, k)`. -/
  uh : ℕ → ℕ → ℕ → List (List (List ℚ))
  /-- First part of the balanced flux in brick `(i, j, k)`. -/
  sx : ℕ → ℕ → ℕ → List (List (List ℚ))
  /-- Second part of the balanced flux. -/
  sy : ℕ → ℕ → ℕ → List (List (List ℚ))
  /-- Third part of the balanced flux. -/
  sz : ℕ → ℕ → ℕ → List (List (List ℚ))
  /-- The value of `u` on the held faces. -/
  g : List (List (List ℚ))
  /-- Brick `(i, j, k)` is part of the solid. -/
  inside : ℕ → ℕ → ℕ → Bool
  /-- The face on the plane `x = x i` of brick row `(j, k)` is insulated (otherwise held). It
  matters only where that face is on the boundary of the solid. -/
  insX : ℕ → ℕ → ℕ → Bool
  /-- The face on the plane `y = y j` at `(i, k)` is insulated (otherwise held). -/
  insY : ℕ → ℕ → ℕ → Bool
  /-- The face on the plane `z = z k` at `(i, j)` is insulated (otherwise held). -/
  insZ : ℕ → ℕ → ℕ → Bool

/-- Two polynomials in two variables are the same. -/
def same2 (p q : List (List ℚ)) : Bool := Poly2.isZero (Poly2.add p (Poly2.smul (-1) q))

lemma ev_same2 {p q : List (List ℚ)} (h : same2 p q = true) (v : ℝ × ℝ) :
    Poly2.ev p v = Poly2.ev q v := by
  have := Poly2.ev_eq_zero_of_isZero _ h v
  rw [Poly2.ev_add, Poly2.ev_smul] at this
  push_cast at this
  linarith

namespace Brick

variable (P : Brick)

/-- Brick `(i, j, k)` has a neighbour in the solid across its face `x = x (i + 1)`. -/
def openXp (i j k : ℕ) : Bool := decide (i + 1 < P.N) && P.inside (i + 1) j k

/-- … across its face `x = x i`. -/
def openXm (i j k : ℕ) : Bool := decide (0 < i) && P.inside (i - 1) j k

/-- … across its face `y = y (j + 1)`. -/
def openYp (i j k : ℕ) : Bool := decide (j + 1 < P.M) && P.inside i (j + 1) k

/-- … across its face `y = y j`. -/
def openYm (i j k : ℕ) : Bool := decide (0 < j) && P.inside i (j - 1) k

/-- … across its face `z = z (k + 1)`. -/
def openZp (i j k : ℕ) : Bool := decide (k + 1 < P.K) && P.inside i j (k + 1)

/-- … across its face `z = z k`. -/
def openZm (i j k : ℕ) : Bool := decide (0 < k) && P.inside i j (k - 1)

/-- A face `x = t` on the boundary: no flow across it if insulated, `u_h = g` on it if held. -/
def bndX (ins : Bool) (uh sx : List (List (List ℚ))) (t : ℚ) : Bool :=
  (!ins || Poly2.isZero (atX sx t)) && (ins || same2 (atX uh t) (atX P.g t))

/-- A face `y = t` on the boundary. -/
def bndY (ins : Bool) (uh sy : List (List (List ℚ))) (t : ℚ) : Bool :=
  (!ins || Poly2.isZero (atY sy t)) && (ins || same2 (atY uh t) (atY P.g t))

/-- A face `z = t` on the boundary. -/
def bndZ (ins : Bool) (uh sz : List (List (List ℚ))) (t : ℚ) : Bool :=
  (!ins || Poly2.isZero (atZ sz t)) && (ins || same2 (atZ uh t) (atZ P.g t))

/-- The checks on brick `(i, j, k)`, if it is part of the solid: `a > 0`, `c ≥ 0`, balance,
continuity with the neighbours, and the faces on the boundary. -/
def cellOk (i j k : ℕ) : Bool :=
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
def q (i j k : ℕ) : List (List (List ℚ)) :=
  let tx := add (P.sx i j k) (smul (-P.a i j k) (dx (P.uh i j k)))
  let ty := add (P.sy i j k) (smul (-P.a i j k) (dy (P.uh i j k)))
  let tz := add (P.sz i j k) (smul (-P.a i j k) (dz (P.uh i j k)))
  smul (1 / P.a i j k) (add (add (mul tx tx) (mul ty ty)) (mul tz tz))

/-- The bound `η² = Σ ∫ |σ − a ∇u_h|² / a` over the bricks of the solid. -/
def eta2 : ℚ :=
  ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
    if P.inside i j k then
      intBox (P.q i j k) (P.x i) (P.x (i + 1)) (P.y j) (P.y (j + 1)) (P.z k) (P.z (k + 1))
    else 0

/-- What `ok` says, for real numbers. A face point is `v : ℝ × ℝ`: `(y, z)` on a face `x = t`,
`(x, z)` on a face `y = t`, `(x, y)` on a face `z = t`. -/
structure Facts : Prop where
  a_pos : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → 0 < P.a i j k
  c_nonneg : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → 0 ≤ P.c i j k
  x_lt : ∀ i < P.N, P.x i < P.x (i + 1)
  y_lt : ∀ j < P.M, P.y j < P.y (j + 1)
  z_lt : ∀ k < P.K, P.z k < P.z (k + 1)
  bal : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → ∀ w,
    ev (dx (P.sx i j k)) w + ev (dy (P.sy i j k)) w + ev (dz (P.sz i j k)) w + ev (P.f i j k) w -
      P.c i j k * ev (P.uh i j k) w = 0
  uhX : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openXp i j k → ∀ v : ℝ × ℝ,
    ev (P.uh i j k) (P.x (i + 1), v) = ev (P.uh (i + 1) j k) (P.x (i + 1), v)
  sxX : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openXp i j k → ∀ v : ℝ × ℝ,
    ev (P.sx i j k) (P.x (i + 1), v) = ev (P.sx (i + 1) j k) (P.x (i + 1), v)
  uhY : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openYp i j k → ∀ v : ℝ × ℝ,
    ev (P.uh i j k) (v.1, (P.y (j + 1), v.2)) = ev (P.uh i (j + 1) k) (v.1, (P.y (j + 1), v.2))
  syY : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openYp i j k → ∀ v : ℝ × ℝ,
    ev (P.sy i j k) (v.1, (P.y (j + 1), v.2)) = ev (P.sy i (j + 1) k) (v.1, (P.y (j + 1), v.2))
  uhZ : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openZp i j k → ∀ v : ℝ × ℝ,
    ev (P.uh i j k) (v.1, (v.2, P.z (k + 1))) = ev (P.uh i j (k + 1)) (v.1, (v.2, P.z (k + 1)))
  szZ : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openZp i j k → ∀ v : ℝ × ℝ,
    ev (P.sz i j k) (v.1, (v.2, P.z (k + 1))) = ev (P.sz i j (k + 1)) (v.1, (v.2, P.z (k + 1)))
  /-- The face `x = x (i + 1)` on the boundary: no flow if insulated, `u_h = g` if held. -/
  xp : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openXp i j k = false →
    (P.insX (i + 1) j k = true → ∀ v : ℝ × ℝ, ev (P.sx i j k) (P.x (i + 1), v) = 0) ∧
    (P.insX (i + 1) j k = false → ∀ v : ℝ × ℝ,
      ev (P.uh i j k) (P.x (i + 1), v) = ev P.g (P.x (i + 1), v))
  /-- The face `x = x i` on the boundary. -/
  xm : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openXm i j k = false →
    (P.insX i j k = true → ∀ v : ℝ × ℝ, ev (P.sx i j k) (P.x i, v) = 0) ∧
    (P.insX i j k = false → ∀ v : ℝ × ℝ, ev (P.uh i j k) (P.x i, v) = ev P.g (P.x i, v))
  /-- The face `y = y (j + 1)` on the boundary. -/
  yp : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openYp i j k = false →
    (P.insY i (j + 1) k = true → ∀ v : ℝ × ℝ, ev (P.sy i j k) (v.1, (P.y (j + 1), v.2)) = 0) ∧
    (P.insY i (j + 1) k = false → ∀ v : ℝ × ℝ,
      ev (P.uh i j k) (v.1, (P.y (j + 1), v.2)) = ev P.g (v.1, (P.y (j + 1), v.2)))
  /-- The face `y = y j` on the boundary. -/
  ym : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openYm i j k = false →
    (P.insY i j k = true → ∀ v : ℝ × ℝ, ev (P.sy i j k) (v.1, (P.y j, v.2)) = 0) ∧
    (P.insY i j k = false → ∀ v : ℝ × ℝ,
      ev (P.uh i j k) (v.1, (P.y j, v.2)) = ev P.g (v.1, (P.y j, v.2)))
  /-- The face `z = z (k + 1)` on the boundary. -/
  zp : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openZp i j k = false →
    (P.insZ i j (k + 1) = true → ∀ v : ℝ × ℝ, ev (P.sz i j k) (v.1, (v.2, P.z (k + 1))) = 0) ∧
    (P.insZ i j (k + 1) = false → ∀ v : ℝ × ℝ,
      ev (P.uh i j k) (v.1, (v.2, P.z (k + 1))) = ev P.g (v.1, (v.2, P.z (k + 1))))
  /-- The face `z = z k` on the boundary. -/
  zm : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openZm i j k = false →
    (P.insZ i j k = true → ∀ v : ℝ × ℝ, ev (P.sz i j k) (v.1, (v.2, P.z k)) = 0) ∧
    (P.insZ i j k = false → ∀ v : ℝ × ℝ,
      ev (P.uh i j k) (v.1, (v.2, P.z k)) = ev P.g (v.1, (v.2, P.z k)))

variable {P}

lemma bndX_parts {ins : Bool} {uh sx : List (List (List ℚ))} {t : ℚ}
    (h : P.bndX ins uh sx t = true) :
    (ins = true → ∀ v : ℝ × ℝ, ev sx (t, v) = 0) ∧
      (ins = false → ∀ v : ℝ × ℝ, ev uh (t, v) = ev P.g (t, v)) := by
  simp only [bndX, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun e v => ?_, fun e v => ?_⟩
  · rw [← ev_atX]; exact Poly2.ev_eq_zero_of_isZero _ (h.1.resolve_left (by simp [e])) v
  · rw [← ev_atX, ← ev_atX]; exact ev_same2 (h.2.resolve_left (by simp [e])) v

lemma bndY_parts {ins : Bool} {uh sy : List (List (List ℚ))} {t : ℚ}
    (h : P.bndY ins uh sy t = true) :
    (ins = true → ∀ v : ℝ × ℝ, ev sy (v.1, ((t : ℝ), v.2)) = 0) ∧
      (ins = false → ∀ v : ℝ × ℝ, ev uh (v.1, ((t : ℝ), v.2)) = ev P.g (v.1, ((t : ℝ), v.2))) := by
  simp only [bndY, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun e v => ?_, fun e v => ?_⟩
  · rw [← ev_atY]; exact Poly2.ev_eq_zero_of_isZero _ (h.1.resolve_left (by simp [e])) _
  · rw [← ev_atY, ← ev_atY]; exact ev_same2 (h.2.resolve_left (by simp [e])) _

lemma bndZ_parts {ins : Bool} {uh sz : List (List (List ℚ))} {t : ℚ}
    (h : P.bndZ ins uh sz t = true) :
    (ins = true → ∀ v : ℝ × ℝ, ev sz (v.1, (v.2, (t : ℝ))) = 0) ∧
      (ins = false → ∀ v : ℝ × ℝ, ev uh (v.1, (v.2, (t : ℝ))) = ev P.g (v.1, (v.2, (t : ℝ)))) := by
  simp only [bndZ, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun e v => ?_, fun e v => ?_⟩
  · rw [← ev_atZ]; exact Poly2.ev_eq_zero_of_isZero _ (h.1.resolve_left (by simp [e])) _
  · rw [← ev_atZ, ← ev_atZ]; exact ev_same2 (h.2.resolve_left (by simp [e])) _

/-- The checks of one brick of the solid, by name. -/
structure CellParts (P : Brick) (i j k : ℕ) : Prop where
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

/-- The checks of one brick of the solid, by name. -/
lemma cell_parts {i j k : ℕ} (h : P.cellOk i j k = true) (hp : P.inside i j k = true) :
    CellParts P i j k := by
  simp only [cellOk, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hc⟩, hb⟩, xp⟩, xpB⟩, xmB⟩, yp⟩, ypB⟩, ymB⟩, zp⟩, zpB⟩, zmB⟩ := h
  exact ⟨ha, hc, hb, fun e => xp.resolve_left (by simp [e]),
    fun e => xpB.resolve_left (by simp [e]), fun e => xmB.resolve_left (by simp [e]),
    fun e => yp.resolve_left (by simp [e]), fun e => ypB.resolve_left (by simp [e]),
    fun e => ymB.resolve_left (by simp [e]), fun e => zp.resolve_left (by simp [e]),
    fun e => zpB.resolve_left (by simp [e]), fun e => zmB.resolve_left (by simp [e])⟩

/-- **The checks say what `Facts` states.** -/
lemma facts (h : P.ok = true) : P.Facts := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, hc⟩ := h
  have c := fun i (hi : i < P.N) j (hj : j < P.M) k (hk : k < P.K)
    (hp : P.inside i j k = true) => cell_parts (hc i hi j hj k hk) hp
  refine ⟨fun i hi j hj k hk hp => (c i hi j hj k hk hp).ha,
    fun i hi j hj k hk hp => (c i hi j hj k hk hp).hc, hx, hy, hz,
    fun i hi j hj k hk hp w => ?_,
    fun i hi j hj k hk hp e v => ?_, fun i hi j hj k hk hp e v => ?_,
    fun i hi j hj k hk hp e v => ?_, fun i hi j hj k hk hp e v => ?_,
    fun i hi j hj k hk hp e v => ?_, fun i hi j hj k hk hp e v => ?_,
    fun i hi j hj k hk hp e => bndX_parts ((c i hi j hj k hk hp).xpB e),
    fun i hi j hj k hk hp e => bndX_parts ((c i hi j hj k hk hp).xmB e),
    fun i hi j hj k hk hp e => bndY_parts ((c i hi j hj k hk hp).ypB e),
    fun i hi j hj k hk hp e => bndY_parts ((c i hi j hj k hk hp).ymB e),
    fun i hi j hj k hk hp e => bndZ_parts ((c i hi j hj k hk hp).zpB e),
    fun i hi j hj k hk hp e => bndZ_parts ((c i hi j hj k hk hp).zmB e)⟩
  · have := ev_eq_zero_of_isZero _ (c i hi j hj k hk hp).hb w
    simp only [ev_add, ev_smul, Rat.cast_neg] at this
    linarith
  · rw [← ev_atX, ← ev_atX]; exact ev_same2 ((c i hi j hj k hk hp).xp e).1 v
  · rw [← ev_atX, ← ev_atX]; exact ev_same2 ((c i hi j hj k hk hp).xp e).2 v
  · rw [← ev_atY, ← ev_atY]; exact ev_same2 ((c i hi j hj k hk hp).yp e).1 v
  · rw [← ev_atY, ← ev_atY]; exact ev_same2 ((c i hi j hj k hk hp).yp e).2 v
  · rw [← ev_atZ, ← ev_atZ]; exact ev_same2 ((c i hi j hj k hk hp).zp e).1 v
  · rw [← ev_atZ, ← ev_atZ]; exact ev_same2 ((c i hi j hj k hk hp).zp e).2 v

/-! ### Exact solutions -/

/-- Brick `(i, j, k)`, closed. -/
def cell (i j k : ℕ) : Set (ℝ × ℝ × ℝ) :=
  Div3.box (P.x i) (P.x (i + 1)) (P.y j) (P.y (j + 1)) (P.z k) (P.z (k + 1))

/-- The inside of brick `(i, j, k)`, without its faces. -/
def inner (i j k : ℕ) : Set (ℝ × ℝ × ℝ) :=
  Div3.ibox (P.x i) (P.x (i + 1)) (P.y j) (P.y (j + 1)) (P.z k) (P.z (k + 1))

/-- The twelve edges of brick `(i, j, k)`. -/
def edg (i j k : ℕ) : Set (ℝ × ℝ × ℝ) :=
  Div3.edges (P.x i) (P.x (i + 1)) (P.y j) (P.y (j + 1)) (P.z k) (P.z (k + 1))

/-- The open face of brick `(i, j, k)` across `x`, as a set of `(y, z)`. -/
def faceX (j k : ℕ) : Set (ℝ × ℝ) := Ioo (P.y j : ℝ) (P.y (j + 1)) ×ˢ Ioo (P.z k : ℝ) (P.z (k + 1))

/-- The open face across `y`, as a set of `(x, z)`. -/
def faceY (i k : ℕ) : Set (ℝ × ℝ) := Ioo (P.x i : ℝ) (P.x (i + 1)) ×ˢ Ioo (P.z k : ℝ) (P.z (k + 1))

/-- The open face across `z`, as a set of `(x, y)`. -/
def faceZ (i j : ℕ) : Set (ℝ × ℝ) := Ioo (P.x i : ℝ) (P.x (i + 1)) ×ˢ Ioo (P.y j : ℝ) (P.y (j + 1))

end Brick

/-- The weight `1 + (t − t₀)^(−β) + (t₁ − t)^(−β)`: large near both ends of `(t₀, t₁)`. -/
noncomputable def wgt (t₀ t₁ β t : ℝ) : ℝ := 1 + (t - t₀) ^ (-β) + (t₁ - t) ^ (-β)

namespace Brick

variable (P : Brick)

/-- An exact solution, given brick by brick. In brick `(i, j, k)` it is a function `u i j k`, with
first derivatives `ux`, `uy`, `uz` and second derivatives inside the brick, continuous there,
satisfying the equation of that brick there. `u` is continuous on the closed brick; its slope is
continuous on the closed brick except on the twelve edges. Its energy is finite. Near the edges
the slope may grow without limit, but `|∂u/∂x| ≤ C W(y) W(z)` (and alike), with
`W(t) = 1 + (t − t₀)^(−β) + (t₁ − t)^(−β)`, `β < 1` (`near`). A slope that grows like `ρ^(−β)` near
an edge (`ρ` the distance to it) has such a bound. Neighbouring bricks agree on their shared face
in value and in flow `a ∂u/∂n`. On the faces on the boundary, `u = g` where held and no flow
where insulated. -/
structure Sol where
  /-- The solution in brick `(i, j, k)`. -/
  u : ℕ → ℕ → ℕ → ℝ × ℝ × ℝ → ℝ
  /-- `∂u/∂x`. -/
  ux : ℕ → ℕ → ℕ → ℝ × ℝ × ℝ → ℝ
  /-- `∂u/∂y`. -/
  uy : ℕ → ℕ → ℕ → ℝ × ℝ × ℝ → ℝ
  /-- `∂u/∂z`. -/
  uz : ℕ → ℕ → ℕ → ℝ × ℝ × ℝ → ℝ
  /-- The derivative of `ux`, as a linear map. -/
  dX : ℕ → ℕ → ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ
  /-- The derivative of `uy`. -/
  dY : ℕ → ℕ → ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ
  /-- The derivative of `uz`. -/
  dZ : ℕ → ℕ → ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ
  du : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → ∀ w ∈ P.inner i j k,
    HasFDerivAt (u i j k) (ux i j k w • ex + uy i j k w • ey + uz i j k w • ez) w
  dux : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → ∀ w ∈ P.inner i j k,
    HasFDerivAt (ux i j k) (dX i j k w) w
  duy : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → ∀ w ∈ P.inner i j k,
    HasFDerivAt (uy i j k) (dY i j k w) w
  duz : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → ∀ w ∈ P.inner i j k,
    HasFDerivAt (uz i j k) (dZ i j k w) w
  /-- The second derivatives are continuous inside the brick. -/
  c2 : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k →
    ContinuousOn (dX i j k) (P.inner i j k) ∧ ContinuousOn (dY i j k) (P.inner i j k) ∧
      ContinuousOn (dZ i j k) (P.inner i j k)
  cu : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → ContinuousOn (u i j k) (P.cell i j k)
  cux : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k →
    ContinuousOn (ux i j k) (P.cell i j k \ P.edg i j k)
  cuy : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k →
    ContinuousOn (uy i j k) (P.cell i j k \ P.edg i j k)
  cuz : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k →
    ContinuousOn (uz i j k) (P.cell i j k \ P.edg i j k)
  /-- Finite energy. -/
  fin : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k →
    IntegrableOn (fun w => ux i j k w ^ 2 + uy i j k w ^ 2 + uz i j k w ^ 2) (P.cell i j k)
  /-- Near the edges, the slope grows no faster than `C W W`. -/
  near : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → ∃ C β : ℝ, β < 1 ∧
    (∀ w ∈ P.cell i j k, (w.2.1, w.2.2) ∈ P.faceX j k → |ux i j k w| ≤
      C * (wgt (P.y j) (P.y (j + 1)) β w.2.1 * wgt (P.z k) (P.z (k + 1)) β w.2.2)) ∧
    (∀ w ∈ P.cell i j k, (w.1, w.2.2) ∈ P.faceY i k → |uy i j k w| ≤
      C * (wgt (P.x i) (P.x (i + 1)) β w.1 * wgt (P.z k) (P.z (k + 1)) β w.2.2)) ∧
    (∀ w ∈ P.cell i j k, (w.1, w.2.1) ∈ P.faceZ i j → |uz i j k w| ≤
      C * (wgt (P.x i) (P.x (i + 1)) β w.1 * wgt (P.y j) (P.y (j + 1)) β w.2.1))
  eq : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → ∀ w ∈ P.inner i j k,
    -(P.a i j k : ℝ) * (dX i j k w ex' + dY i j k w ey' + dZ i j k w ez') +
      P.c i j k * u i j k w = ev (P.f i j k) w
  /-- Across the face `x = x (i + 1)`, to a neighbour: the same value and flow `a ∂u/∂x`. -/
  matchX : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openXp i j k →
    ∀ v ∈ P.faceX j k, u i j k (P.x (i + 1), v) = u (i + 1) j k (P.x (i + 1), v) ∧
      P.a i j k * ux i j k (P.x (i + 1), v) = P.a (i + 1) j k * ux (i + 1) j k (P.x (i + 1), v)
  /-- Across the face `y = y (j + 1)`. -/
  matchY : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openYp i j k →
    ∀ v ∈ P.faceY i k, u i j k (v.1, (P.y (j + 1), v.2)) = u i (j + 1) k (v.1, (P.y (j + 1), v.2)) ∧
      P.a i j k * uy i j k (v.1, (P.y (j + 1), v.2)) =
        P.a i (j + 1) k * uy i (j + 1) k (v.1, (P.y (j + 1), v.2))
  /-- Across the face `z = z (k + 1)`. -/
  matchZ : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openZp i j k →
    ∀ v ∈ P.faceZ i j, u i j k (v.1, (v.2, P.z (k + 1))) = u i j (k + 1) (v.1, (v.2, P.z (k + 1))) ∧
      P.a i j k * uz i j k (v.1, (v.2, P.z (k + 1))) =
        P.a i j (k + 1) * uz i j (k + 1) (v.1, (v.2, P.z (k + 1)))
  /-- The face `x = x (i + 1)` on the boundary: held (`u = g`) or insulated (`∂u/∂x = 0`). -/
  edgeXp : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openXp i j k = false →
    ∀ v ∈ P.faceX j k,
    (P.insX (i + 1) j k = false → u i j k (P.x (i + 1), v) = ev P.g (P.x (i + 1), v)) ∧
      (P.insX (i + 1) j k = true → ux i j k (P.x (i + 1), v) = 0)
  /-- The face `x = x i` on the boundary. -/
  edgeXm : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openXm i j k = false →
    ∀ v ∈ P.faceX j k, (P.insX i j k = false → u i j k (P.x i, v) = ev P.g (P.x i, v)) ∧
      (P.insX i j k = true → ux i j k (P.x i, v) = 0)
  /-- The face `y = y (j + 1)` on the boundary. -/
  edgeYp : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openYp i j k = false →
    ∀ v ∈ P.faceY i k, (P.insY i (j + 1) k = false →
      u i j k (v.1, (P.y (j + 1), v.2)) = ev P.g (v.1, (P.y (j + 1), v.2))) ∧
      (P.insY i (j + 1) k = true → uy i j k (v.1, (P.y (j + 1), v.2)) = 0)
  /-- The face `y = y j` on the boundary. -/
  edgeYm : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openYm i j k = false →
    ∀ v ∈ P.faceY i k, (P.insY i j k = false →
      u i j k (v.1, (P.y j, v.2)) = ev P.g (v.1, (P.y j, v.2))) ∧
      (P.insY i j k = true → uy i j k (v.1, (P.y j, v.2)) = 0)
  /-- The face `z = z (k + 1)` on the boundary. -/
  edgeZp : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openZp i j k = false →
    ∀ v ∈ P.faceZ i j, (P.insZ i j (k + 1) = false →
      u i j k (v.1, (v.2, P.z (k + 1))) = ev P.g (v.1, (v.2, P.z (k + 1)))) ∧
      (P.insZ i j (k + 1) = true → uz i j k (v.1, (v.2, P.z (k + 1))) = 0)
  /-- The face `z = z k` on the boundary. -/
  edgeZm : ∀ i < P.N, ∀ j < P.M, ∀ k < P.K, P.inside i j k → P.openZm i j k = false →
    ∀ v ∈ P.faceZ i j, (P.insZ i j k = false →
      u i j k (v.1, (v.2, P.z k)) = ev P.g (v.1, (v.2, P.z k))) ∧
      (P.insZ i j k = true → uz i j k (v.1, (v.2, P.z k)) = 0)

/-! ### Facts about one brick -/

variable {P}

/-- A set of zero volume that holds the edges of brick `(i, j, k)`: the points with `x` or `y`
on the brick's faces. -/
def null (i j : ℕ) : Set (ℝ × ℝ × ℝ) :=
  ({(P.x i : ℝ), (P.x (i + 1) : ℝ)} ×ˢ univ) ∪
    (univ ×ˢ ({(P.y j : ℝ), (P.y (j + 1) : ℝ)} ×ˢ univ))

lemma edg_sub (i j k : ℕ) : P.edg i j k ⊆ P.null i j := by
  intro w hw
  simp only [edg, Div3.edges, mem_ofPred_eq] at hw
  simp only [null, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_univ, and_true,
    true_and]
  tauto

lemma null_meas (i j : ℕ) : MeasurableSet (P.null i j) :=
  ((((measurableSet_singleton _).insert _)).prod MeasurableSet.univ).union
    (MeasurableSet.univ.prod (((measurableSet_singleton _).insert _).prod MeasurableSet.univ))

lemma null_zero (i j : ℕ) : volume (P.null i j) = 0 := by
  have h1 : (volume : Measure ℝ) {(P.x i : ℝ), (P.x (i + 1) : ℝ)} = 0 :=
    (Set.toFinite _).measure_zero _
  have h2 : (volume : Measure ℝ) {(P.y j : ℝ), (P.y (j + 1) : ℝ)} = 0 :=
    (Set.toFinite _).measure_zero _
  refine measure_union_null ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod, h1, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      h2, zero_mul, mul_zero]

lemma cell_finite (i j k : ℕ) : volume (P.cell i j k) < ⊤ := isCompact_Icc.measure_lt_top

/-- A statement that holds inside the brick holds at almost every point of it. -/
lemma ae_cell {p : ℝ × ℝ × ℝ → Prop} {i j k : ℕ} (h : ∀ w ∈ P.inner i j k, p w) :
    ∀ᵐ w ∂(volume.restrict (P.cell i j k)), p w := by
  rw [cell, ← Measure.restrict_congr_set (Div3.box_ae _ _ _ _ _ _)]
  exact (ae_restrict_iff' (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))).2
    (Eventually.of_forall h)

/-- A function continuous except on the edges and below `K w + K'` with `w` integrable is
integrable on the brick. -/
lemma int_bound {i j k : ℕ} {g w : ℝ × ℝ × ℝ → ℝ} (hw : IntegrableOn w (P.cell i j k))
    (hg : ContinuousOn g (P.cell i j k \ P.edg i j k)) (K K' : ℝ)
    (hb : ∀ v ∈ P.cell i j k \ P.edg i j k, |g v| ≤ K * w v + K') :
    IntegrableOn g (P.cell i j k) :=
  Hypercircle2.integrableOn_of_bound measurableSet_Icc (P.null_meas i j) (P.null_zero i j)
    (P.cell_finite i j k) hw (hg.mono (sdiff_subset_sdiff_right (P.edg_sub i j k))) K K'
    fun v hv => hb v ⟨hv.1, fun h => hv.2 (P.edg_sub i j k h)⟩

/-- The product of two slopes with finite energy is integrable: `|f g| ≤ f² + g²`. -/
lemma int_mul {i j k : ℕ} {f g : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (P.cell i j k \ P.edg i j k))
    (hg : ContinuousOn g (P.cell i j k \ P.edg i j k))
    (if2 : IntegrableOn (fun w => f w ^ 2) (P.cell i j k))
    (ig2 : IntegrableOn (fun w => g w ^ 2) (P.cell i j k)) :
    IntegrableOn (fun w => f w * g w) (P.cell i j k) :=
  P.int_bound (if2.add ig2) (hf.mul hg) 1 0 fun w _ => by
    simpa using Hypercircle2.Plate.abs_mul_le' (f w) (g w)

/-- A function continuous on the closed brick is integrable there. -/
lemma int_cont {i j k : ℕ} {g : ℝ × ℝ × ℝ → ℝ} (hg : ContinuousOn g (P.cell i j k)) :
    IntegrableOn g (P.cell i j k) :=
  hg.integrableOn_compact isCompact_Icc

/-- A slope with integrable square, times a function continuous on the brick, is integrable. -/
lemma int_slope {i j k : ℕ} {f r : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (P.cell i j k \ P.edg i j k))
    (if2 : IntegrableOn (fun w => f w ^ 2) (P.cell i j k)) (hr : ContinuousOn r (P.cell i j k)) :
    IntegrableOn (fun w => f w * r w) (P.cell i j k) :=
  P.int_mul hf (hr.mono sdiff_subset) if2 (P.int_cont (hr.pow 2))

/-- A function continuous on the open rectangle and below an integrable `g` is integrable on the
closed rectangle. -/
lemma face_int {c d e f : ℝ} {φ g : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (Ioo c d ×ˢ Ioo e f))
    (hg : IntegrableOn g (Icc (c, e) (d, f))) (hb : ∀ v ∈ Ioo c d ×ˢ Ioo e f, |φ v| ≤ g v) :
    IntegrableOn φ (Icc (c, e) (d, f)) := by
  rw [← integrableOn_congr_set_ae (Div3.rect_ae c d e f)]
  have hO : MeasurableSet (Ioo c d ×ˢ Ioo e f) := measurableSet_Ioo.prod measurableSet_Ioo
  refine Integrable.mono' (hg.mono_set fun v hv => Div3.ioo_rect hv)
    (hφ.aestronglyMeasurable hO) ((ae_restrict_iff' hO).2 (Eventually.of_forall fun v hv => ?_))
  rw [Real.norm_eq_abs]; exact hb v hv

/-- The weight has a finite integral over `[t₀, t₁]` when `β < 1`. -/
lemma int_wgt {t₀ t₁ β : ℝ} (h : t₀ < t₁) (hβ : β < 1) :
    IntegrableOn (wgt t₀ t₁ β) (Icc t₀ t₁) := by
  have := (integrableOn_const (μ := volume) (s := Icc t₀ t₁) (C := (1 : ℝ))
    (by simp)).add (Hypercircle2.integrableOn_corner h hβ)
  refine this.congr_fun (fun t _ => ?_) measurableSet_Icc
  simp only [wgt, Pi.add_apply]; ring

/-- The product of the weights in two directions has a finite integral over the rectangle. -/
lemma int_wgt2 {c d e f β : ℝ} (hcd : c < d) (hef : e < f) (hβ : β < 1) :
    IntegrableOn (fun v : ℝ × ℝ => wgt c d β v.1 * wgt e f β v.2) (Icc (c, e) (d, f)) := by
  have h := (int_wgt hcd hβ).mul_prod (int_wgt hef hβ)
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Icc_prod_Icc] at h
  exact h

namespace Sol

variable (S : P.Sol)

/-- The error `u − u_h` in brick `(i, j, k)`. -/
noncomputable def e (i j k : ℕ) (w : ℝ × ℝ × ℝ) : ℝ := S.u i j k w - ev (P.uh i j k) w

/-- `a ∂u/∂x − σx`. -/
noncomputable def hx (i j k : ℕ) (w : ℝ × ℝ × ℝ) : ℝ :=
  P.a i j k * S.ux i j k w - ev (P.sx i j k) w

/-- `a ∂u/∂y − σy`. -/
noncomputable def hy (i j k : ℕ) (w : ℝ × ℝ × ℝ) : ℝ :=
  P.a i j k * S.uy i j k w - ev (P.sy i j k) w

/-- `a ∂u/∂z − σz`. -/
noncomputable def hz (i j k : ℕ) (w : ℝ × ℝ × ℝ) : ℝ :=
  P.a i j k * S.uz i j k w - ev (P.sz i j k) w

/-- The derivative of a polynomial, as a linear map. -/
noncomputable def pD (p : List (List (List ℚ))) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  ev (dx p) w • ex + ev (dy p) w • ey + ev (dz p) w • ez

/-- The derivative of `e`. -/
noncomputable def eD (i j k : ℕ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (S.ux i j k w • ex + S.uy i j k w • ey + S.uz i j k w • ez) - pD (P.uh i j k) w

variable {i j k : ℕ}

lemma hasFDerivAt_e (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    {w : ℝ × ℝ × ℝ} (hw : w ∈ P.inner i j k) : HasFDerivAt (S.e i j k) (S.eD i j k w) w :=
  (S.du i hi j hj k hk hp w hw).sub (hasFDerivAt_ev (P.uh i j k) w)

lemma hasFDerivAt_hx (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    {w : ℝ × ℝ × ℝ} (hw : w ∈ P.inner i j k) :
    HasFDerivAt (S.hx i j k) ((P.a i j k : ℝ) • S.dX i j k w - pD (P.sx i j k) w) w :=
  ((S.dux i hi j hj k hk hp w hw).const_mul (P.a i j k : ℝ)).sub (hasFDerivAt_ev (P.sx i j k) w)

lemma hasFDerivAt_hy (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    {w : ℝ × ℝ × ℝ} (hw : w ∈ P.inner i j k) :
    HasFDerivAt (S.hy i j k) ((P.a i j k : ℝ) • S.dY i j k w - pD (P.sy i j k) w) w :=
  ((S.duy i hi j hj k hk hp w hw).const_mul (P.a i j k : ℝ)).sub (hasFDerivAt_ev (P.sy i j k) w)

lemma hasFDerivAt_hz (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    {w : ℝ × ℝ × ℝ} (hw : w ∈ P.inner i j k) :
    HasFDerivAt (S.hz i j k) ((P.a i j k : ℝ) • S.dZ i j k w - pD (P.sz i j k) w) w :=
  ((S.duz i hi j hj k hk hp w hw).const_mul (P.a i j k : ℝ)).sub (hasFDerivAt_ev (P.sz i j k) w)

/-- The integrand `∇e · (a ∇u − σ) + c e²`. -/
noncomputable def A (i j k : ℕ) (w : ℝ × ℝ × ℝ) : ℝ :=
  (S.ux i j k w - ev (dx (P.uh i j k)) w) * S.hx i j k w +
    (S.uy i j k w - ev (dy (P.uh i j k)) w) * S.hy i j k w +
    (S.uz i j k w - ev (dz (P.uh i j k)) w) * S.hz i j k w + P.c i j k * S.e i j k w ^ 2

attribute [local fun_prop] continuous_ev

lemma contE (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    ContinuousOn (S.e i j k) (P.cell i j k) :=
  (S.cu i hi j hj k hk hp).sub (continuous_ev _).continuousOn

lemma int_x2 (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    IntegrableOn (fun w => S.ux i j k w ^ 2) (P.cell i j k) :=
  P.int_bound (S.fin i hi j hj k hk hp) ((S.cux i hi j hj k hk hp).pow 2) 1 0 fun w _ => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (S.uy i j k w), sq_nonneg (S.uz i j k w)]

lemma int_y2 (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    IntegrableOn (fun w => S.uy i j k w ^ 2) (P.cell i j k) :=
  P.int_bound (S.fin i hi j hj k hk hp) ((S.cuy i hi j hj k hk hp).pow 2) 1 0 fun w _ => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (S.ux i j k w), sq_nonneg (S.uz i j k w)]

lemma int_z2 (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    IntegrableOn (fun w => S.uz i j k w ^ 2) (P.cell i j k) :=
  P.int_bound (S.fin i hi j hj k hk hp) ((S.cuz i hi j hj k hk hp).pow 2) 1 0 fun w _ => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (S.ux i j k w), sq_nonneg (S.uy i j k w)]

/-- One part of `A`: `(s − p) (a s − q)` with `s` a slope, integrable. -/
lemma int_part {s : ℝ × ℝ × ℝ → ℝ} (hs : ContinuousOn s (P.cell i j k \ P.edg i j k))
    (hs2 : IntegrableOn (fun w => s w ^ 2) (P.cell i j k)) (a : ℝ) (p q : List (List (List ℚ))) :
    IntegrableOn (fun w => (s w - ev p w) * (a * s w - ev q w)) (P.cell i j k) := by
  have h := ((hs2.const_mul a).add (P.int_slope hs hs2 (r := fun w => -(ev q w + a * ev p w))
    (by fun_prop))).add (P.int_cont (i := i) (j := j) (k := k)
      (g := fun w => ev p w * ev q w) (by fun_prop))
  refine IntegrableOn.congr_fun h (fun w _ => ?_) measurableSet_Icc
  simp only [Pi.add_apply]; ring

/-- The integrand `A` is integrable on the brick. -/
lemma intA (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    IntegrableOn (S.A i j k) (P.cell i j k) := by
  have cE := S.contE hi hj hk hp
  have h := (((int_part (P := P) (S.cux i hi j hj k hk hp) (S.int_x2 hi hj hk hp) (P.a i j k)
    (dx (P.uh i j k)) (P.sx i j k)).add (int_part (P := P) (S.cuy i hi j hj k hk hp)
    (S.int_y2 hi hj hk hp) (P.a i j k) (dy (P.uh i j k)) (P.sy i j k))).add
    (int_part (P := P) (S.cuz i hi j hj k hk hp) (S.int_z2 hi hj hk hp) (P.a i j k)
    (dz (P.uh i j k)) (P.sz i j k))).add (P.int_cont (i := i) (j := j) (k := k)
      (g := fun w => (P.c i j k : ℝ) * S.e i j k w ^ 2) (by fun_prop))
  refine IntegrableOn.congr_fun h (fun w _ => ?_) measurableSet_Icc
  simp only [A, hx, hy, hz, Pi.add_apply]

/-- One part of the energy density: `a (s − p)²`, integrable. -/
lemma int_sq {s : ℝ × ℝ × ℝ → ℝ} (hs : ContinuousOn s (P.cell i j k \ P.edg i j k))
    (hs2 : IntegrableOn (fun w => s w ^ 2) (P.cell i j k)) (a : ℝ) (p : List (List (List ℚ))) :
    IntegrableOn (fun w => a * (s w - ev p w) ^ 2) (P.cell i j k) := by
  have h := ((hs2.const_mul a).add (P.int_slope hs hs2 (r := fun w => -(2 * a * ev p w))
    (by fun_prop))).add (P.int_cont (i := i) (j := j) (k := k)
      (g := fun w => a * ev p w ^ 2) (by fun_prop))
  refine IntegrableOn.congr_fun h (fun w _ => ?_) measurableSet_Icc
  simp only [Pi.add_apply]; ring

/-- The energy density is integrable on the brick. -/
lemma intE (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    IntegrableOn (fun w => (P.a i j k : ℝ) * ((S.ux i j k w - ev (dx (P.uh i j k)) w) ^ 2 +
      (S.uy i j k w - ev (dy (P.uh i j k)) w) ^ 2 + (S.uz i j k w - ev (dz (P.uh i j k)) w) ^ 2) +
      P.c i j k * S.e i j k w ^ 2) (P.cell i j k) := by
  have cE := S.contE hi hj hk hp
  have h := (((int_sq (P := P) (S.cux i hi j hj k hk hp) (S.int_x2 hi hj hk hp) (P.a i j k)
    (dx (P.uh i j k))).add (int_sq (P := P) (S.cuy i hi j hj k hk hp) (S.int_y2 hi hj hk hp)
    (P.a i j k) (dy (P.uh i j k)))).add (int_sq (P := P) (S.cuz i hi j hj k hk hp)
    (S.int_z2 hi hj hk hp) (P.a i j k) (dz (P.uh i j k)))).add
    (P.int_cont (i := i) (j := j) (k := k)
      (g := fun w => (P.c i j k : ℝ) * S.e i j k w ^ 2) (by fun_prop))
  refine IntegrableOn.congr_fun h (fun w _ => ?_) measurableSet_Icc
  simp only [Pi.add_apply]; ring

/-- `|e (a s − q)| ≤ E (|a| X + R)` when `|e| ≤ E`, `|q| ≤ R`, `|s| ≤ X`. -/
lemma bnd {e s q a E R X : ℝ} (he : |e| ≤ E) (hq : |q| ≤ R) (hs : |s| ≤ X) :
    |e * (a * s - q)| ≤ E * (|a| * X + R) := by
  rw [abs_mul]
  refine mul_le_mul he ?_ (abs_nonneg _) ((abs_nonneg _).trans he)
  calc |a * s - q| ≤ |a| * |s| + |q| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ |a| * X + R := by gcongr

/-- Flow of `e (a ∇u − σ)` across the face `x = t` of brick `(i, j, k)`. -/
noncomputable def fx (i j k : ℕ) (t : ℝ) : ℝ :=
  ∫ v in Icc ((P.y j : ℝ), (P.z k : ℝ)) ((P.y (j + 1) : ℝ), (P.z (k + 1) : ℝ)),
    S.e i j k (t, v) * S.hx i j k (t, v)

/-- Flow across the face `y = t`. -/
noncomputable def fy (i j k : ℕ) (t : ℝ) : ℝ :=
  ∫ p in Icc ((P.x i : ℝ), (P.z k : ℝ)) ((P.x (i + 1) : ℝ), (P.z (k + 1) : ℝ)),
    S.e i j k (p.1, (t, p.2)) * S.hy i j k (p.1, (t, p.2))

/-- Flow across the face `z = t`. -/
noncomputable def fz (i j k : ℕ) (t : ℝ) : ℝ :=
  ∫ p in Icc ((P.x i : ℝ), (P.y j : ℝ)) ((P.x (i + 1) : ℝ), (P.y (j + 1) : ℝ)),
    S.e i j k (p.1, (p.2, t)) * S.hz i j k (p.1, (p.2, t))

lemma inner_sub : P.inner i j k ⊆ P.cell i j k \ P.edg i j k := fun _ hw =>
  ⟨Div3.mem_box (Ioo_subset_Icc_self hw.1) (Div3.ioo_rect hw.2),
    Div3.not_edge_x hw.2.1 hw.2.2⟩

/-- The derivative of `e (a ∂u/∂x − σx)`. -/
noncomputable def FX (i j k : ℕ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  S.e i j k w • ((P.a i j k : ℝ) • S.dX i j k w - pD (P.sx i j k) w) + S.hx i j k w • S.eD i j k w

/-- The derivative of `e (a ∂u/∂y − σy)`. -/
noncomputable def FY (i j k : ℕ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  S.e i j k w • ((P.a i j k : ℝ) • S.dY i j k w - pD (P.sy i j k) w) + S.hy i j k w • S.eD i j k w

/-- The derivative of `e (a ∂u/∂z − σz)`. -/
noncomputable def FZ (i j k : ℕ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  S.e i j k w • ((P.a i j k : ℝ) • S.dZ i j k w - pD (P.sz i j k) w) + S.hz i j k w • S.eD i j k w

/-- Inside the brick, the divergence of `e (a ∇u − σ)` is `A`, because `a Δu = c u − f` and
`div σ = c u_h − f`. -/
lemma div_eq (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    {w : ℝ × ℝ × ℝ} (hw : w ∈ P.inner i j k) :
    S.FX i j k w Div3.ux + S.FY i j k w Div3.uy + S.FZ i j k w Div3.uz = S.A i j k w := by
  have h1 := S.eq i hi j hj k hk hp w hw
  have h2 := hf.bal i hi j hj k hk hp w
  simp only [ex', ey', ez', Div3.ux, Div3.uy, Div3.uz] at h1
  simp only [FX, FY, FZ, pD, eD, A, e, add_apply, sub_apply, smul_apply, ex_apply, ey_apply,
    ez_apply, Div3.ux, Div3.uy, Div3.uz, smul_eq_mul]
  linear_combination (-(S.u i j k w - ev (P.uh i j k) w)) * h1 +
    (-(S.u i j k w - ev (P.uh i j k) w)) * h2

lemma cont_inner {g : ℝ × ℝ × ℝ → ℝ} (h : ContinuousOn g (P.cell i j k \ P.edg i j k)) :
    ContinuousOn g (P.inner i j k) :=
  h.mono inner_sub

lemma cont_pD (p : List (List (List ℚ))) (s : Set (ℝ × ℝ × ℝ)) : ContinuousOn (pD p) s :=
  (((continuous_ev _).continuousOn.smul continuousOn_const).add
    ((continuous_ev _).continuousOn.smul continuousOn_const)).add
    ((continuous_ev _).continuousOn.smul continuousOn_const)

lemma cont_eD (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    ContinuousOn (S.eD i j k) (P.inner i j k) :=
  ((((cont_inner (S.cux i hi j hj k hk hp)).smul continuousOn_const).add
    ((cont_inner (S.cuy i hi j hj k hk hp)).smul continuousOn_const)).add
    ((cont_inner (S.cuz i hi j hj k hk hp)).smul continuousOn_const)).sub (cont_pD _ _)

lemma cont_h {s : ℝ × ℝ × ℝ → ℝ} (hs : ContinuousOn s (P.cell i j k \ P.edg i j k)) (a : ℝ)
    (q : List (List (List ℚ))) :
    ContinuousOn (fun w => a * s w - ev q w) (P.cell i j k \ P.edg i j k) :=
  (continuous_const.continuousOn.mul hs).sub (continuous_ev _).continuousOn

lemma cont_FX (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    ContinuousOn (S.FX i j k) (P.inner i j k) := by
  have c1 : ContinuousOn (S.e i j k) (P.inner i j k) :=
    (S.contE hi hj hk hp).mono fun _ hw => (inner_sub hw).1
  have c2 : ContinuousOn (fun w => (P.a i j k : ℝ) • S.dX i j k w - pD (P.sx i j k) w)
      (P.inner i j k) :=
    (((S.c2 i hi j hj k hk hp).1).const_smul (P.a i j k : ℝ)).sub (cont_pD _ _)
  have c3 : ContinuousOn (S.hx i j k) (P.inner i j k) := by
    unfold hx; exact cont_inner (cont_h (S.cux i hi j hj k hk hp) _ _)
  unfold FX
  exact (c1.smul c2).add (c3.smul (S.cont_eD hi hj hk hp))

lemma cont_FY (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    ContinuousOn (S.FY i j k) (P.inner i j k) := by
  have c1 : ContinuousOn (S.e i j k) (P.inner i j k) :=
    (S.contE hi hj hk hp).mono fun _ hw => (inner_sub hw).1
  have c2 : ContinuousOn (fun w => (P.a i j k : ℝ) • S.dY i j k w - pD (P.sy i j k) w)
      (P.inner i j k) :=
    (((S.c2 i hi j hj k hk hp).2.1).const_smul (P.a i j k : ℝ)).sub (cont_pD _ _)
  have c3 : ContinuousOn (S.hy i j k) (P.inner i j k) := by
    unfold hy; exact cont_inner (cont_h (S.cuy i hi j hj k hk hp) _ _)
  unfold FY
  exact (c1.smul c2).add (c3.smul (S.cont_eD hi hj hk hp))

lemma cont_FZ (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    ContinuousOn (S.FZ i j k) (P.inner i j k) := by
  have c1 : ContinuousOn (S.e i j k) (P.inner i j k) :=
    (S.contE hi hj hk hp).mono fun _ hw => (inner_sub hw).1
  have c2 : ContinuousOn (fun w => (P.a i j k : ℝ) • S.dZ i j k w - pD (P.sz i j k) w)
      (P.inner i j k) :=
    (((S.c2 i hi j hj k hk hp).2.2).const_smul (P.a i j k : ℝ)).sub (cont_pD _ _)
  have c3 : ContinuousOn (S.hz i j k) (P.inner i j k) := by
    unfold hz; exact cont_inner (cont_h (S.cuz i hi j hj k hk hp) _ _)
  unfold FZ
  exact (c1.smul c2).add (c3.smul (S.cont_eD hi hj hk hp))

/-- A bound for the error on a brick. -/
lemma e_bound (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k) :
    ∃ E : ℝ, ∀ w ∈ P.cell i j k, |S.e i j k w| ≤ E := by
  obtain ⟨E, hE⟩ := isCompact_Icc.exists_bound_of_continuousOn (S.contE hi hj hk hp)
  exact ⟨E, fun w hw => by simpa [Real.norm_eq_abs] using hE w hw⟩

/-- A bound for a polynomial on a brick. -/
lemma p_bound (p : List (List (List ℚ))) (i j k : ℕ) :
    ∃ R : ℝ, ∀ w ∈ P.cell i j k, |ev p w| ≤ R := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_ev p).continuousOn (s := P.cell i j k))
  exact ⟨R, fun w hw => by simpa [Real.norm_eq_abs] using hR w hw⟩

/-- **Divergence theorem on a brick**: `∫ (∇e · (a ∇u − σ) + c e²)` is the flow of `e (a ∇u − σ)`
out through the six faces. It holds although the slope of `u` may blow up along the edges
(`Div3.integral_divergence_box_edges`). -/
lemma integral_A (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K)
    (hp : P.inside i j k) :
    ∫ w in P.cell i j k, S.A i j k w =
      (∫ v in Icc ((P.y j : ℝ), (P.z k : ℝ)) ((P.y (j + 1) : ℝ), (P.z (k + 1) : ℝ)),
        (S.e i j k (P.x (i + 1), v) * S.hx i j k (P.x (i + 1), v) -
          S.e i j k (P.x i, v) * S.hx i j k (P.x i, v))) +
      (∫ p in Icc ((P.x i : ℝ), (P.z k : ℝ)) ((P.x (i + 1) : ℝ), (P.z (k + 1) : ℝ)),
        (S.e i j k (p.1, (P.y (j + 1), p.2)) * S.hy i j k (p.1, (P.y (j + 1), p.2)) -
          S.e i j k (p.1, (P.y j, p.2)) * S.hy i j k (p.1, (P.y j, p.2)))) +
      ∫ p in Icc ((P.x i : ℝ), (P.y j : ℝ)) ((P.x (i + 1) : ℝ), (P.y (j + 1) : ℝ)),
        (S.e i j k (p.1, (p.2, P.z (k + 1))) * S.hz i j k (p.1, (p.2, P.z (k + 1))) -
          S.e i j k (p.1, (p.2, P.z k)) * S.hz i j k (p.1, (p.2, P.z k))) := by
  have hx0 : (P.x i : ℝ) < P.x (i + 1) := by exact_mod_cast hf.x_lt i hi
  have hy0 : (P.y j : ℝ) < P.y (j + 1) := by exact_mod_cast hf.y_lt j hj
  have hz0 : (P.z k : ℝ) < P.z (k + 1) := by exact_mod_cast hf.z_lt k hk
  have ce := (S.contE hi hj hk hp).mono (sdiff_subset (t := P.edg i j k))
  have hint : IntegrableOn (fun w => S.FX i j k w Div3.ux + S.FY i j k w Div3.uy +
      S.FZ i j k w Div3.uz) (P.cell i j k) :=
    (S.intA hi hj hk hp).congr_fun_ae (P.ae_cell fun w hw => (S.div_eq hf hi hj hk hp hw).symm)
  obtain ⟨E, nE⟩ := S.e_bound hi hj hk hp
  obtain ⟨R1, hR1⟩ := p_bound (P := P) (P.sx i j k) i j k
  obtain ⟨R2, hR2⟩ := p_bound (P := P) (P.sy i j k) i j k
  obtain ⟨R3, hR3⟩ := p_bound (P := P) (P.sz i j k) i j k
  obtain ⟨C, β, hβ, nx, ny, nz⟩ := S.near i hi j hj k hk hp
  have ia : ∀ {c d e f : ℝ}, c < d → e < f → ∀ R : ℝ, IntegrableOn (fun v : ℝ × ℝ =>
      E * (|(P.a i j k : ℝ)| * (C * (wgt c d β v.1 * wgt e f β v.2)) + R)) (Icc (c, e) (d, f)) :=
    fun hcd hef R => ((((int_wgt2 hcd hef hβ).const_mul C).const_mul _).add
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)).const_mul E
  have hd := Div3.integral_divergence_box_edges hx0 hy0 hz0
    (fun w => S.e i j k w * S.hx i j k w) (fun w => S.e i j k w * S.hy i j k w)
    (fun w => S.e i j k w * S.hz i j k w) (S.FX i j k) (S.FY i j k) (S.FZ i j k)
    (ce.mul (cont_h (S.cux i hi j hj k hk hp) _ _))
    (ce.mul (cont_h (S.cuy i hi j hj k hk hp) _ _))
    (ce.mul (cont_h (S.cuz i hi j hj k hk hp) _ _))
    (fun w hw => (S.hasFDerivAt_e hi hj hk hp hw).mul (S.hasFDerivAt_hx hi hj hk hp hw))
    (fun w hw => (S.hasFDerivAt_e hi hj hk hp hw).mul (S.hasFDerivAt_hy hi hj hk hp hw))
    (fun w hw => (S.hasFDerivAt_e hi hj hk hp hw).mul (S.hasFDerivAt_hz hi hj hk hp hw))
    (S.cont_FX hi hj hk hp) (S.cont_FY hi hj hk hp) (S.cont_FZ hi hj hk hp)
    hint _ (ia hy0 hz0 R1)
    (fun x hx v hv => by
      have hw : (x, v) ∈ P.cell i j k := Div3.mem_box hx (Div3.ioo_rect hv)
      exact bnd (nE _ hw) (hR1 _ hw) (nx _ hw hv))
    _ (ia hx0 hz0 R2)
    (fun y hy p hp' => by
      have hw : (p.1, (y, p.2)) ∈ P.cell i j k :=
        Div3.mem_box (Ioo_subset_Icc_self hp'.1) (Div3.mem_rect hy (Ioo_subset_Icc_self hp'.2))
      exact bnd (nE _ hw) (hR2 _ hw) (ny _ hw hp'))
    _ (ia hx0 hy0 R3)
    (fun z hz p hp' => by
      have hw : (p.1, (p.2, z)) ∈ P.cell i j k :=
        Div3.mem_box (Ioo_subset_Icc_self hp'.1) (Div3.mem_rect (Ioo_subset_Icc_self hp'.2) hz)
      exact bnd (nE _ hw) (hR3 _ hw) (nz _ hw hp'))
  have e1 : ∫ w in P.cell i j k, S.A i j k w = ∫ w in P.cell i j k,
      (S.FX i j k w Div3.ux + S.FY i j k w Div3.uy + S.FZ i j k w Div3.uz) :=
    integral_congr_ae (P.ae_cell fun w hw => (S.div_eq hf hi hj hk hp hw).symm)
  exact e1.trans hd

/-! ### Each face term is integrable -/

/-- The flow `e (a ∂u/∂x − σx)` on a face `x = t` of the brick is integrable. -/
lemma intFX (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    {t : ℝ} (ht : t ∈ Icc (P.x i : ℝ) (P.x (i + 1))) :
    IntegrableOn (fun v => S.e i j k (t, v) * S.hx i j k (t, v))
      (Icc ((P.y j : ℝ), (P.z k : ℝ)) ((P.y (j + 1) : ℝ), (P.z (k + 1) : ℝ))) := by
  have hy0 : (P.y j : ℝ) < P.y (j + 1) := by exact_mod_cast hf.y_lt j hj
  have hz0 : (P.z k : ℝ) < P.z (k + 1) := by exact_mod_cast hf.z_lt k hk
  obtain ⟨E, nE⟩ := S.e_bound hi hj hk hp
  obtain ⟨R, hR⟩ := p_bound (P := P) (P.sx i j k) i j k
  obtain ⟨C, β, hβ, nx, -, -⟩ := S.near i hi j hj k hk hp
  have hc : ContinuousOn (fun w => S.e i j k w * S.hx i j k w) (P.cell i j k \ P.edg i j k) :=
    ((S.contE hi hj hk hp).mono sdiff_subset).mul (by
      unfold hx; exact cont_h (S.cux i hi j hj k hk hp) _ _)
  refine face_int (hc.comp (continuous_const.prodMk continuous_id).continuousOn
    fun v hv => Div3.mem_x ht hv) (((((int_wgt2 hy0 hz0 hβ).const_mul C).const_mul
      |(P.a i j k : ℝ)|).add (integrableOn_const isCompact_Icc.measure_lt_top.ne
        (C := R))).const_mul E) fun v hv => ?_
  have hw := (Div3.mem_x ht hv).1
  exact bnd (nE _ hw) (hR _ hw) (nx _ hw hv)

/-- The flow on a face `y = t` of the brick is integrable. -/
lemma intFY (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    {t : ℝ} (ht : t ∈ Icc (P.y j : ℝ) (P.y (j + 1))) :
    IntegrableOn (fun p : ℝ × ℝ => S.e i j k (p.1, (t, p.2)) * S.hy i j k (p.1, (t, p.2)))
      (Icc ((P.x i : ℝ), (P.z k : ℝ)) ((P.x (i + 1) : ℝ), (P.z (k + 1) : ℝ))) := by
  have hx0 : (P.x i : ℝ) < P.x (i + 1) := by exact_mod_cast hf.x_lt i hi
  have hz0 : (P.z k : ℝ) < P.z (k + 1) := by exact_mod_cast hf.z_lt k hk
  obtain ⟨E, nE⟩ := S.e_bound hi hj hk hp
  obtain ⟨R, hR⟩ := p_bound (P := P) (P.sy i j k) i j k
  obtain ⟨C, β, hβ, -, ny, -⟩ := S.near i hi j hj k hk hp
  have hc : ContinuousOn (fun w => S.e i j k w * S.hy i j k w) (P.cell i j k \ P.edg i j k) :=
    ((S.contE hi hj hk hp).mono sdiff_subset).mul (by
      unfold hy; exact cont_h (S.cuy i hi j hj k hk hp) _ _)
  refine face_int (hc.comp (continuous_fst.prodMk (continuous_const.prodMk
    continuous_snd)).continuousOn fun p hp' => Div3.mem_y ht hp')
    (((((int_wgt2 hx0 hz0 hβ).const_mul C).const_mul |(P.a i j k : ℝ)|).add
      (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := R))).const_mul E)
    fun p hp' => ?_
  have hw := (Div3.mem_y ht hp').1
  exact bnd (nE _ hw) (hR _ hw) (ny _ hw hp')

/-- The flow on a face `z = t` of the brick is integrable. -/
lemma intFZ (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    {t : ℝ} (ht : t ∈ Icc (P.z k : ℝ) (P.z (k + 1))) :
    IntegrableOn (fun p : ℝ × ℝ => S.e i j k (p.1, (p.2, t)) * S.hz i j k (p.1, (p.2, t)))
      (Icc ((P.x i : ℝ), (P.y j : ℝ)) ((P.x (i + 1) : ℝ), (P.y (j + 1) : ℝ))) := by
  have hx0 : (P.x i : ℝ) < P.x (i + 1) := by exact_mod_cast hf.x_lt i hi
  have hy0 : (P.y j : ℝ) < P.y (j + 1) := by exact_mod_cast hf.y_lt j hj
  obtain ⟨E, nE⟩ := S.e_bound hi hj hk hp
  obtain ⟨R, hR⟩ := p_bound (P := P) (P.sz i j k) i j k
  obtain ⟨C, β, hβ, -, -, nz⟩ := S.near i hi j hj k hk hp
  have hc : ContinuousOn (fun w => S.e i j k w * S.hz i j k w) (P.cell i j k \ P.edg i j k) :=
    ((S.contE hi hj hk hp).mono sdiff_subset).mul (by
      unfold hz; exact cont_h (S.cuz i hi j hj k hk hp) _ _)
  refine face_int (hc.comp (continuous_fst.prodMk (continuous_snd.prodMk
    continuous_const)).continuousOn fun p hp' => Div3.mem_z ht hp')
    (((((int_wgt2 hx0 hy0 hβ).const_mul C).const_mul |(P.a i j k : ℝ)|).add
      (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := R))).const_mul E)
    fun p hp' => ?_
  have hw := (Div3.mem_z ht hp').1
  exact bnd (nE _ hw) (hR _ hw) (nz _ hw hp')

/-- `∫ A` over the brick, as the flow out of each face minus the flow in. -/
lemma integral_A' (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K)
    (hp : P.inside i j k) :
    ∫ w in P.cell i j k, S.A i j k w =
      (S.fx i j k (P.x (i + 1)) - S.fx i j k (P.x i)) +
      (S.fy i j k (P.y (j + 1)) - S.fy i j k (P.y j)) +
      (S.fz i j k (P.z (k + 1)) - S.fz i j k (P.z k)) := by
  have hx0 : (P.x i : ℝ) ≤ P.x (i + 1) := by exact_mod_cast (hf.x_lt i hi).le
  have hy0 : (P.y j : ℝ) ≤ P.y (j + 1) := by exact_mod_cast (hf.y_lt j hj).le
  have hz0 : (P.z k : ℝ) ≤ P.z (k + 1) := by exact_mod_cast (hf.z_lt k hk).le
  rw [S.integral_A hf hi hj hk hp,
    integral_sub (S.intFX hf hi hj hk hp ⟨hx0, le_rfl⟩) (S.intFX hf hi hj hk hp ⟨le_rfl, hx0⟩),
    integral_sub (S.intFY hf hi hj hk hp ⟨hy0, le_rfl⟩) (S.intFY hf hi hj hk hp ⟨le_rfl, hy0⟩),
    integral_sub (S.intFZ hf hi hj hk hp ⟨hz0, le_rfl⟩) (S.intFZ hf hi hj hk hp ⟨le_rfl, hz0⟩)]
  rfl

/-! ### The energy on one brick -/

/-- The energy of the error on brick `(i, j, k)`: `∫ (a |∇u − ∇u_h|² + c (u − u_h)²)`. -/
noncomputable def energy (i j k : ℕ) : ℝ :=
  ∫ w in P.cell i j k, ((P.a i j k : ℝ) * ((S.ux i j k w - ev (dx (P.uh i j k)) w) ^ 2 +
    (S.uy i j k w - ev (dy (P.uh i j k)) w) ^ 2 + (S.uz i j k w - ev (dz (P.uh i j k)) w) ^ 2) +
    P.c i j k * S.e i j k w ^ 2)

/-- `q` written out: `|σ − a ∇u_h|² / a`. -/
lemma ev_q (i j k : ℕ) (w : ℝ × ℝ × ℝ) :
    ev (P.q i j k) w = ((ev (P.sx i j k) w - P.a i j k * ev (dx (P.uh i j k)) w) ^ 2 +
      (ev (P.sy i j k) w - P.a i j k * ev (dy (P.uh i j k)) w) ^ 2 +
      (ev (P.sz i j k) w - P.a i j k * ev (dz (P.uh i j k)) w) ^ 2) / P.a i j k := by
  simp only [q, ev_smul, ev_add, ev_mul]
  push_cast
  ring

/-- The energy on one brick is at most `2 ∫ A + ∫ |σ − a ∇u_h|² / a`. -/
lemma energy_cell (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K)
    (hp : P.inside i j k) :
    S.energy i j k ≤ 2 * (∫ w in P.cell i j k, S.A i j k w) +
      ∫ w in P.cell i j k, ev (P.q i j k) w := by
  have ha : (0 : ℝ) < P.a i j k := by exact_mod_cast hf.a_pos i hi j hj k hk hp
  have iA : IntegrableOn (S.A i j k) (P.cell i j k) := S.intA hi hj hk hp
  have iQ : IntegrableOn (ev (P.q i j k)) (P.cell i j k) :=
    (continuous_ev _).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_const_mul, ← integral_add (iA.const_mul 2) iQ]
  refine setIntegral_mono_on (S.intE hi hj hk hp)
    ((iA.const_mul 2).add iQ) measurableSet_Icc fun w _ => ?_
  rw [ev_q]
  have p1 := Hypercircle2.Plate.Sol.pw (x := S.ux i j k w - ev (dx (P.uh i j k)) w)
    (p := S.hx i j k w) (t := ev (P.sx i j k) w - P.a i j k * ev (dx (P.uh i j k)) w) ha
    (by simp only [hx]; ring)
  have p2 := Hypercircle2.Plate.Sol.pw (x := S.uy i j k w - ev (dy (P.uh i j k)) w)
    (p := S.hy i j k w) (t := ev (P.sy i j k) w - P.a i j k * ev (dy (P.uh i j k)) w) ha
    (by simp only [hy]; ring)
  have p3 := Hypercircle2.Plate.Sol.pw (x := S.uz i j k w - ev (dz (P.uh i j k)) w)
    (p := S.hz i j k w) (t := ev (P.sz i j k) w - P.a i j k * ev (dz (P.uh i j k)) w) ha
    (by simp only [hz]; ring)
  have hc : (0 : ℝ) ≤ P.c i j k := by exact_mod_cast hf.c_nonneg i hi j hj k hk hp
  have p4 := mul_nonneg hc (sq_nonneg (S.e i j k w))
  simp only [A, add_div]
  linarith

/-! ### Face terms cancel -/

/-- Two integrals over a closed rectangle are equal when the integrands agree inside it. -/
lemma face_congr {c d e f : ℝ} {F G : ℝ × ℝ → ℝ} (h : ∀ v ∈ Ioo c d ×ˢ Ioo e f, F v = G v) :
    ∫ v in Icc (c, e) (d, f), F v = ∫ v in Icc (c, e) (d, f), G v := by
  rw [← setIntegral_congr_set (Div3.rect_ae c d e f),
    ← setIntegral_congr_set (Div3.rect_ae c d e f)]
  exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) h

/-- An integral over a closed rectangle is 0 when the integrand is 0 inside it. -/
lemma face_zero {c d e f : ℝ} {F : ℝ × ℝ → ℝ} (h : ∀ v ∈ Ioo c d ×ˢ Ioo e f, F v = 0) :
    ∫ v in Icc (c, e) (d, f), F v = 0 :=
  (face_congr (G := fun _ => 0) h).trans (by simp)

lemma fx_eq (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    (ho : P.openXp i j k = true) : S.fx i j k (P.x (i + 1)) = S.fx (i + 1) j k (P.x (i + 1)) :=
  face_congr fun v hv => by
    obtain ⟨m1, m2⟩ := S.matchX i hi j hj k hk hp ho v hv
    simp only [e, hx, m1, hf.uhX i hi j hj k hk hp ho v, hf.sxX i hi j hj k hk hp ho v, m2]

lemma fy_eq (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    (ho : P.openYp i j k = true) : S.fy i j k (P.y (j + 1)) = S.fy i (j + 1) k (P.y (j + 1)) :=
  face_congr fun v hv => by
    obtain ⟨m1, m2⟩ := S.matchY i hi j hj k hk hp ho v hv
    simp only [e, hy, m1, hf.uhY i hi j hj k hk hp ho v, hf.syY i hi j hj k hk hp ho v, m2]

lemma fz_eq (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    (ho : P.openZp i j k = true) : S.fz i j k (P.z (k + 1)) = S.fz i j (k + 1) (P.z (k + 1)) :=
  face_congr fun v hv => by
    obtain ⟨m1, m2⟩ := S.matchZ i hi j hj k hk hp ho v hv
    simp only [e, hz, m1, hf.uhZ i hi j hj k hk hp ho v, hf.szZ i hi j hj k hk hp ho v, m2]

lemma fxp_zero (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    (ho : P.openXp i j k = false) : S.fx i j k (P.x (i + 1)) = 0 :=
  face_zero fun v hv => by
    have hb := S.edgeXp i hi j hj k hk hp ho v hv
    have hc := hf.xp i hi j hj k hk hp ho
    cases h : P.insX (i + 1) j k
    · simp [e, hb.1 h, hc.2 h v]
    · simp [hx, hb.2 h, hc.1 h v]

lemma fxm_zero (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    (ho : P.openXm i j k = false) : S.fx i j k (P.x i) = 0 :=
  face_zero fun v hv => by
    have hb := S.edgeXm i hi j hj k hk hp ho v hv
    have hc := hf.xm i hi j hj k hk hp ho
    cases h : P.insX i j k
    · simp [e, hb.1 h, hc.2 h v]
    · simp [hx, hb.2 h, hc.1 h v]

lemma fyp_zero (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    (ho : P.openYp i j k = false) : S.fy i j k (P.y (j + 1)) = 0 :=
  face_zero fun v hv => by
    have hb := S.edgeYp i hi j hj k hk hp ho v hv
    have hc := hf.yp i hi j hj k hk hp ho
    cases h : P.insY i (j + 1) k
    · simp [e, hb.1 h, hc.2 h v]
    · simp [hy, hb.2 h, hc.1 h v]

lemma fym_zero (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    (ho : P.openYm i j k = false) : S.fy i j k (P.y j) = 0 :=
  face_zero fun v hv => by
    have hb := S.edgeYm i hi j hj k hk hp ho v hv
    have hc := hf.ym i hi j hj k hk hp ho
    cases h : P.insY i j k
    · simp [e, hb.1 h, hc.2 h v]
    · simp [hy, hb.2 h, hc.1 h v]

lemma fzp_zero (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    (ho : P.openZp i j k = false) : S.fz i j k (P.z (k + 1)) = 0 :=
  face_zero fun v hv => by
    have hb := S.edgeZp i hi j hj k hk hp ho v hv
    have hc := hf.zp i hi j hj k hk hp ho
    cases h : P.insZ i j (k + 1)
    · simp [e, hb.1 h, hc.2 h v]
    · simp [hz, hb.2 h, hc.1 h v]

lemma fzm_zero (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hk : k < P.K) (hp : P.inside i j k)
    (ho : P.openZm i j k = false) : S.fz i j k (P.z k) = 0 :=
  face_zero fun v hv => by
    have hb := S.edgeZm i hi j hj k hk hp ho v hv
    have hc := hf.zm i hi j hj k hk hp ho
    cases h : P.insZ i j k
    · simp [e, hb.1 h, hc.2 h v]
    · simp [hz, hb.2 h, hc.1 h v]

/-- The face terms of all bricks add up to 0 over the solid. -/
lemma sum_A (hf : P.Facts) :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
      (if P.inside i j k then ∫ w in P.cell i j k, S.A i j k w else 0) = 0 := by
  open Hypercircle2.Plate.Sol in
  have hX : ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
      (if P.inside i j k then S.fx i j k (P.x (i + 1)) - S.fx i j k (P.x i) else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hj := Finset.mem_range.1 hj
    have hk := Finset.mem_range.1 hk
    refine tele2 (fun i => P.inside i j k) _ _ P.N (fun i h hp hq => ?_)
      (fun i hi hp ho => ?_) (fun i hi hp ho => ?_)
    · exact S.fx_eq hf (by omega) hj hk hp (by simp [openXp, h, hq])
    · exact S.fxp_zero hf hi hj hk hp ho
    · exact S.fxm_zero hf hi hj hk hp ho
  open Hypercircle2.Plate.Sol in
  have hY : ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
      (if P.inside i j k then S.fy i j k (P.y (j + 1)) - S.fy i j k (P.y j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hi := Finset.mem_range.1 hi
    have hk := Finset.mem_range.1 hk
    refine tele2 (fun j => P.inside i j k) _ _ P.M (fun j h hp hq => ?_)
      (fun j hj hp ho => ?_) (fun j hj hp ho => ?_)
    · exact S.fy_eq hf hi (by omega) hk hp (by simp [openYp, h, hq])
    · exact S.fyp_zero hf hi hj hk hp ho
    · exact S.fym_zero hf hi hj hk hp ho
  open Hypercircle2.Plate.Sol in
  have hZ : ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
      (if P.inside i j k then S.fz i j k (P.z (k + 1)) - S.fz i j k (P.z k) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    refine tele2 (fun k => P.inside i j k) _ _ P.K (fun k h hp hq => ?_)
      (fun k hk hp ho => ?_) (fun k hk hp ho => ?_)
    · exact S.fz_eq hf hi hj (by omega) hp (by simp [openZp, h, hq])
    · exact S.fzp_zero hf hi hj hk hp ho
    · exact S.fzm_zero hf hi hj hk hp ho
  have e : ∀ i ∈ Finset.range P.N, ∀ j ∈ Finset.range P.M, ∀ k ∈ Finset.range P.K,
      (if P.inside i j k then ∫ w in P.cell i j k, S.A i j k w else 0) =
        (if P.inside i j k then S.fx i j k (P.x (i + 1)) - S.fx i j k (P.x i) else 0) +
        (if P.inside i j k then S.fy i j k (P.y (j + 1)) - S.fy i j k (P.y j) else 0) +
        (if P.inside i j k then S.fz i j k (P.z (k + 1)) - S.fz i j k (P.z k) else 0) := by
    intro i hi j hj k hk
    split_ifs with hp
    · exact S.integral_A' hf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
        (Finset.mem_range.1 hk) hp
    · simp
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun k hk => e i hi j hj k hk]
  simp only [Finset.sum_add_distrib]
  rw [hX, hY, hZ]
  ring

/-! ### The bound -/

lemma sum_q (hf : P.Facts) :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
      (if P.inside i j k then ∫ w in P.cell i j k, ev (P.q i j k) w else 0) = (P.eta2 : ℝ) := by
  simp only [eta2, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun k hk => ?_
  cases P.inside i j k
  · simp
  · simp only [↓reduceIte]
    exact integral_box _ (hf.x_lt i (Finset.mem_range.1 hi)).le
      (hf.y_lt j (Finset.mem_range.1 hj)).le (hf.z_lt k (Finset.mem_range.1 hk)).le

/-- **The energy of the error is at most `η²`**: for every exact solution `u`,
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ η²` over the bricks of the solid. -/
theorem energy_le (hf : P.Facts) :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
      (if P.inside i j k then S.energy i j k else 0) ≤ P.eta2 := by
  calc ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
        (if P.inside i j k then S.energy i j k else 0)
      ≤ ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
          (2 * (if P.inside i j k then ∫ w in P.cell i j k, S.A i j k w else 0) +
            (if P.inside i j k then ∫ w in P.cell i j k, ev (P.q i j k) w else 0)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          Finset.sum_le_sum fun k hk => by
            split_ifs with hp
            · exact S.energy_cell hf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
                (Finset.mem_range.1 hk) hp
            · simp
    _ = 2 * (∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
            (if P.inside i j k then ∫ w in P.cell i j k, S.A i j k w else 0)) +
          ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∑ k ∈ Finset.range P.K,
            (if P.inside i j k then ∫ w in P.cell i j k, ev (P.q i j k) w else 0) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = P.eta2 := by rw [S.sum_A hf, sum_q hf]; ring

end Sol

end Brick

end Hypercircle3

end Englib
