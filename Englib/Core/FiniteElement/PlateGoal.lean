/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Plate

/-!
# A guaranteed range for a quantity of interest on a plate

`Core.FiniteElement.Plate` bounds the energy of the error of a finite element solution on a plate.
In two dimensions that says nothing about the error at one point. Engineers often want one number
instead: the average temperature over a region, the total absorption in a fuel zone. Such a
number is `J(u) = Σ ∫ j u` over the cells, for a weight `j` (one polynomial per cell).

The method (goal-oriented error bounds): solve a second, **dual** problem with the weight as its
load, `−a Δz + c z = j`, with the same edges (held at 0 where the plate is held). The producer
gives its finite element solution `z_h` and a balanced flux for it. Then, for every exact
solution `u` and every exact dual solution `z`,

`|J(u) − J_h| ≤ η · η*`

where `η` and `η*` are the energy bounds of the two problems and `J_h` is a number computed
exactly from `u_h`, `z_h` and the data:

`J_h = Σ ∫ (j u_h + f z_h − a ∇z_h · ∇u_h − c z_h u_h)`.

The proof: integrate by parts on the grid (`Parts.sum_zero`) twice, then use the
Cauchy–Schwarz inequality for the energy product.

## Main definitions

* `Plate.Parts`: per-cell data for integrating by parts over the grid.
* `Plate.dual`: the dual plate (same grid, materials and edges).
* `Plate.goalPoly`, `Plate.goalVal`: the polynomial of `J_h` per cell, and `J_h`.

## Main statements

* `Plate.Parts.sum_zero`: **integration by parts over the grid**.
* `Plate.goal_le`: **`(J(u) − J_h)² ≤ η² η*²`**.

## Implementation notes

The exact dual solution `z` must exist in the sense of `Plate.Sol`: matching across cell sides,
with a slope that may grow without limit at cell corners, but more slowly than `1/r`. The
integration by parts (`Parts`) allows the same corner growth.

## Summary

- Contents: one number from a plate solution, such as an average over a region
- Results: **the number lies within `η η*` of a value computed exactly** (a second, dual problem)
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

namespace Hypercircle2

open Poly2

namespace Plate

variable {P : Plate}

/-! ### Integration by parts over the grid -/

/-- Per-cell data for integrating by parts: a function `w` and a flow `(px, py)` on each cell,
with their first derivatives inside the cell. `w` is continuous on the closed cell; the flow is
continuous except at the corners, where `w` times the flow stays below an integrable function.
Across each inner edge, `w` times the flow across the edge is the same on both sides; on each
side on the boundary of the plate it is 0 (either `w = 0` or no flow). Only the cells of the
plate count. -/
structure Parts (P : Plate) where
  /-- The function on cell `(i, j)`. -/
  w : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂w/∂x`. -/
  wx : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂w/∂y`. -/
  wy : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- First part of the flow. -/
  px : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂px/∂x`. -/
  pxx : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂px/∂y`. -/
  pxy : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- Second part of the flow. -/
  py : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂py/∂x`. -/
  pyx : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂py/∂y`. -/
  pyy : ℕ → ℕ → ℝ × ℝ → ℝ
  dw : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z ∈ P.inner i j, HasFDerivAt (w i j)
    (wx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ + wy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  dpx : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z ∈ P.inner i j, HasFDerivAt (px i j)
    (pxx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ + pxy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  dpy : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z ∈ P.inner i j, HasFDerivAt (py i j)
    (pyx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ + pyy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  cw : ∀ i < P.N, ∀ j < P.M, P.inside i j → ContinuousOn (w i j) (P.cell i j)
  cpx : ∀ i < P.N, ∀ j < P.M, P.inside i j → ContinuousOn (px i j) (P.cell i j \ P.crn i j)
  cpy : ∀ i < P.N, ∀ j < P.M, P.inside i j → ContinuousOn (py i j) (P.cell i j \ P.crn i j)
  /-- The integrand `∇w · p + w div p` has a finite integral on the cell. -/
  intF : ∀ i < P.N, ∀ j < P.M, P.inside i j → IntegrableOn (fun z => wx i j z * px i j z +
    wy i j z * py i j z + w i j z * (pxx i j z + pyy i j z)) (P.cell i j)
  /-- Near the corners, `w px` is below an integrable function of `y`. -/
  domX : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∃ g : ℝ → ℝ,
    IntegrableOn g (Icc (P.y j : ℝ) (P.y (j + 1))) ∧ ∀ z ∈ P.cell i j,
      z.2 ∈ Ioo (P.y j : ℝ) (P.y (j + 1)) → |w i j z * px i j z| ≤ g z.2
  /-- Near the corners, `w py` is below an integrable function of `x`. -/
  domY : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∃ g : ℝ → ℝ,
    IntegrableOn g (Icc (P.x i : ℝ) (P.x (i + 1))) ∧ ∀ z ∈ P.cell i j,
      z.1 ∈ Ioo (P.x i : ℝ) (P.x (i + 1)) → |w i j z * py i j z| ≤ g z.1
  matchY : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openT i j →
    ∀ t ∈ Ioo (P.x i : ℝ) (P.x (i + 1)),
    w i j (t, P.y (j + 1)) * py i j (t, P.y (j + 1)) =
      w i (j + 1) (t, P.y (j + 1)) * py i (j + 1) (t, P.y (j + 1))
  matchX : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openR i j →
    ∀ t ∈ Ioo (P.y j : ℝ) (P.y (j + 1)),
    w i j (P.x (i + 1), t) * px i j (P.x (i + 1), t) =
      w (i + 1) j (P.x (i + 1), t) * px (i + 1) j (P.x (i + 1), t)
  edgeT : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openT i j = false →
    ∀ t ∈ Ioo (P.x i : ℝ) (P.x (i + 1)), w i j (t, P.y (j + 1)) * py i j (t, P.y (j + 1)) = 0
  edgeB : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openB i j = false →
    ∀ t ∈ Ioo (P.x i : ℝ) (P.x (i + 1)), w i j (t, P.y j) * py i j (t, P.y j) = 0
  edgeR : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openR i j = false →
    ∀ t ∈ Ioo (P.y j : ℝ) (P.y (j + 1)), w i j (P.x (i + 1), t) * px i j (P.x (i + 1), t) = 0
  edgeL : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openL i j = false →
    ∀ t ∈ Ioo (P.y j : ℝ) (P.y (j + 1)), w i j (P.x i, t) * px i j (P.x i, t) = 0

namespace Parts

variable (Q : P.Parts)

/-- The integrand `∇w · p + w div p` on cell `(i, j)`. -/
noncomputable def F (i j : ℕ) (z : ℝ × ℝ) : ℝ :=
  Q.wx i j z * Q.px i j z + Q.wy i j z * Q.py i j z + Q.w i j z * (Q.pxx i j z + Q.pyy i j z)

/-- Flow of `w p` out through the top edge of cell `(i, j)`. -/
noncomputable def top (i j : ℕ) : ℝ :=
  ∫ t in (P.x i : ℝ)..P.x (i + 1), Q.w i j (t, P.y (j + 1)) * Q.py i j (t, P.y (j + 1))

/-- Flow of `w p` in through the bottom edge. -/
noncomputable def bot (i j : ℕ) : ℝ :=
  ∫ t in (P.x i : ℝ)..P.x (i + 1), Q.w i j (t, P.y j) * Q.py i j (t, P.y j)

/-- Flow of `w p` out through the right edge. -/
noncomputable def rgt (i j : ℕ) : ℝ :=
  ∫ t in (P.y j : ℝ)..P.y (j + 1), Q.w i j (P.x (i + 1), t) * Q.px i j (P.x (i + 1), t)

/-- Flow of `w p` in through the left edge. -/
noncomputable def lft (i j : ℕ) : ℝ :=
  ∫ t in (P.y j : ℝ)..P.y (j + 1), Q.w i j (P.x i, t) * Q.px i j (P.x i, t)

/-- **Divergence theorem on one cell**, with the flow allowed to blow up at the corners. -/
lemma integral_F (hf : P.Facts) {i j : ℕ} (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    ∫ z in P.cell i j, Q.F i j z = (Q.top i j - Q.bot i j) + (Q.rgt i j - Q.lft i j) := by
  have hx0 : (P.x i : ℝ) < P.x (i + 1) := by exact_mod_cast hf.x_lt i hi
  have hy0 : (P.y j : ℝ) < P.y (j + 1) := by exact_mod_cast hf.y_lt j hj
  have cw := (Q.cw i hi j hj hp).mono (sdiff_subset (t := P.crn i j))
  set W := fun z => Q.wx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Q.wy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ
  set X := fun z => Q.pxx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Q.pxy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ
  set Y := fun z => Q.pyx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Q.pyy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ
  have key : ∀ z, (Q.w i j z • X z + Q.px i j z • W z) (1, 0) +
      (Q.w i j z • Y z + Q.py i j z • W z) (0, 1) = Q.F i j z := by
    intro z
    simp only [W, X, Y, F, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, smul_add]
    ring
  have hint : IntegrableOn (fun z => (Q.w i j z • X z + Q.px i j z • W z) (1, 0) +
      (Q.w i j z • Y z + Q.py i j z • W z) (0, 1)) (P.cell i j) :=
    (Q.intF i hi j hj hp).congr_fun (fun z _ => (key z).symm) measurableSet_Icc
  obtain ⟨gF, igF, bF⟩ := Q.domX i hi j hj hp
  obtain ⟨gG, igG, bG⟩ := Q.domY i hi j hj hp
  have hd := integral_divergence_corners hx0 hy0
    (fun z => Q.w i j z * Q.px i j z) (fun z => Q.w i j z * Q.py i j z)
    (fun z => Q.w i j z • X z + Q.px i j z • W z)
    (fun z => Q.w i j z • Y z + Q.py i j z • W z)
    (cw.mul (Q.cpx i hi j hj hp)) (cw.mul (Q.cpy i hi j hj hp))
    (fun z hz => (Q.dw i hi j hj hp z hz).mul (Q.dpx i hi j hj hp z hz))
    (fun z hz => (Q.dw i hi j hj hp z hz).mul (Q.dpy i hi j hj hp z hz)) hint gF igF bF gG igG bG
  have e1 : ∫ z in P.cell i j, Q.F i j z = ∫ z in P.cell i j,
      ((Q.w i j z • X z + Q.px i j z • W z) (1, 0) +
        (Q.w i j z • Y z + Q.py i j z • W z) (0, 1)) :=
    setIntegral_congr_fun measurableSet_Icc fun z _ => (key z).symm
  exact e1.trans hd

/-- **Integration by parts over the grid**: `Σ ∫ (∇w · p + w div p) = 0` over the cells of the
plate. -/
theorem sum_zero (hf : P.Facts) :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
      (if P.inside i j then ∫ z in P.cell i j, Q.F i j z else 0) = 0 := by
  have e : ∀ i ∈ Finset.range P.N, ∀ j ∈ Finset.range P.M,
      (if P.inside i j then ∫ z in P.cell i j, Q.F i j z else 0) =
        (if P.inside i j then Q.top i j - Q.bot i j else 0) +
          (if P.inside i j then Q.rgt i j - Q.lft i j else 0) := by
    intro i hi j hj
    split_ifs with hp
    · exact Q.integral_F hf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hp
    · simp
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => e i hi j hj]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if P.inside i j then Q.rgt i j - Q.lft i j else 0)]
  rw [Finset.sum_eq_zero fun i hi => ?_, Finset.sum_eq_zero fun j hj => ?_, add_zero]
  · have hj := Finset.mem_range.1 hj
    refine Sol.tele2 (fun i => P.inside i j) _ _ P.N (fun i h hp hq => ?_)
      (fun i hi hp ho => ?_) (fun i hi hp ho => ?_)
    · exact Sol.int_congr_Ioo (by exact_mod_cast (hf.y_lt j hj).le) fun t ht =>
        Q.matchX i (by omega) j hj hp (by simp [openR, h, hq]) t ht
    · exact Sol.int_zero_Ioo (by exact_mod_cast (hf.y_lt j hj).le) fun t ht =>
        Q.edgeR i hi j hj hp ho t ht
    · exact Sol.int_zero_Ioo (by exact_mod_cast (hf.y_lt j hj).le) fun t ht =>
        Q.edgeL i hi j hj hp ho t ht
  · have hi := Finset.mem_range.1 hi
    refine Sol.tele2 (fun j => P.inside i j) _ _ P.M (fun j h hp hq => ?_)
      (fun j hj hp ho => ?_) (fun j hj hp ho => ?_)
    · exact Sol.int_congr_Ioo (by exact_mod_cast (hf.x_lt i hi).le) fun t ht =>
        Q.matchY i hi j (by omega) hp (by simp [openT, h, hq]) t ht
    · exact Sol.int_zero_Ioo (by exact_mod_cast (hf.x_lt i hi).le) fun t ht =>
        Q.edgeT i hi j hj hp ho t ht
    · exact Sol.int_zero_Ioo (by exact_mod_cast (hf.x_lt i hi).le) fun t ht =>
        Q.edgeB i hi j hj hp ho t ht

end Parts

/-! ### The dual plate and the computed value `J_h` -/

/-- The dual plate: the same grid, materials and edges as `P`, the weight `jl` as its load, its
held edges at 0, its finite element solution `zh` and its balanced flux `(tx, ty)`. -/
def dual (P : Plate) (jl zh tx ty : ℕ → ℕ → List (List ℚ)) : Plate :=
  { P with f := jl, uh := zh, sx := tx, sy := ty, g := [] }

/-- The integrand of `J_h` on cell `(i, j)`, as a polynomial:
`j u_h + f z_h − a ∇z_h · ∇u_h − c z_h u_h`. -/
def goalPoly (P : Plate) (jl zh : ℕ → ℕ → List (List ℚ)) (i j : ℕ) : List (List ℚ) :=
  add (add (mul (jl i j) (P.uh i j)) (mul (P.f i j) (zh i j)))
    (smul (-1) (add (smul (P.a i j) (add (mul (dx (zh i j)) (dx (P.uh i j)))
      (mul (dy (zh i j)) (dy (P.uh i j))))) (smul (P.c i j) (mul (zh i j) (P.uh i j)))))

/-- **The computed value `J_h`** = `Σ ∫ (j u_h + f z_h − a ∇z_h · ∇u_h − c z_h u_h)` over the
cells of the plate, exactly. -/
def goalVal (P : Plate) (jl zh : ℕ → ℕ → List (List ℚ)) : ℚ :=
  ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
    if P.inside i j then
      intRect (P.goalPoly jl zh i j) (P.x i) (P.x (i + 1)) (P.y j) (P.y (j + 1))
    else 0

lemma ev_goalPoly (jl zh : ℕ → ℕ → List (List ℚ)) (i j : ℕ) (z : ℝ × ℝ) :
    ev (P.goalPoly jl zh i j) z = ev (jl i j) z * ev (P.uh i j) z + ev (P.f i j) z * ev (zh i j) z -
      (P.a i j * (ev (dx (zh i j)) z * ev (dx (P.uh i j)) z +
        ev (dy (zh i j)) z * ev (dy (P.uh i j)) z) +
        P.c i j * (ev (zh i j) z * ev (P.uh i j) z)) := by
  simp only [goalPoly, ev_add, ev_mul, ev_smul]
  push_cast
  ring

lemma ev_nil (z : ℝ × ℝ) : ev [] z = 0 := by simp [ev]

attribute [local fun_prop] continuous_ev

variable {jl zh tx ty : ℕ → ℕ → List (List ℚ)}

/-- The energy product of the error `u − u_h` and the dual error `z − z_h` on cell `(i, j)`:
`a ∇(u − u_h) · ∇(z − z_h) + c (u − u_h) (z − z_h)`. -/
noncomputable def cross (S : P.Sol) (Z : (P.dual jl zh tx ty).Sol) (i j : ℕ) (z : ℝ × ℝ) : ℝ :=
  P.a i j * ((S.ux i j z - ev (dx (P.uh i j)) z) * (Z.ux i j z - ev (dx (zh i j)) z) +
    (S.uy i j z - ev (dy (P.uh i j)) z) * (Z.uy i j z - ev (dy (zh i j)) z)) +
  P.c i j * ((S.u i j z - ev (P.uh i j) z) * (Z.u i j z - ev (zh i j) z))

variable {i j : ℕ}

/-- The integrand of `partsErr` has a finite integral on a cell of the plate. Inside the cell it
equals `a ∇(u − u_h) · ∇z + (u − u_h)(c z − j)`, by the dual equation. -/
lemma intErr (S : P.Sol) (Z : (P.dual jl zh tx ty).Sol) (hi : i < P.N)
    (hj : j < P.M) (hp : P.inside i j) :
    IntegrableOn (fun z => (S.ux i j z - ev (dx (P.uh i j)) z) * (P.a i j * Z.ux i j z) +
      (S.uy i j z - ev (dy (P.uh i j)) z) * (P.a i j * Z.uy i j z) +
      S.e i j z * (P.a i j * Z.uxx i j z + P.a i j * Z.uyy i j z)) (P.cell i j) := by
  have cE := S.contE hi hj hp
  have cZ : ContinuousOn (Z.u i j) (P.cell i j) := Z.cu i hi j hj hp
  set a : ℝ := ((P.a i j : ℚ) : ℝ) with ha
  have zx : ContinuousOn (Z.ux i j) (P.cell i j \ P.crn i j) := Z.cux i hi j hj hp
  have zy : ContinuousOn (Z.uy i j) (P.cell i j \ P.crn i j) := Z.cuy i hi j hj hp
  have zx2 : IntegrableOn (fun z => Z.ux i j z ^ 2) (P.cell i j) := Z.int_ux2 hi hj hp
  have zy2 : IntegrableOn (fun z => Z.uy i j z ^ 2) (P.cell i j) := Z.int_uy2 hi hj hp
  have h1 := (P.int_mul_slopes (S.cux i hi j hj hp) zx (S.int_ux2 hi hj hp) zx2).const_mul a
  have h2 := (P.int_mul_slopes (S.cuy i hi j hj hp) zy (S.int_uy2 hi hj hp) zy2).const_mul a
  have h3 : IntegrableOn (fun z => Z.ux i j z * -(a * ev (dx (P.uh i j)) z)) (P.cell i j) :=
    Z.int_ux hi hj hp (by fun_prop)
  have h4 : IntegrableOn (fun z => Z.uy i j z * -(a * ev (dy (P.uh i j)) z)) (P.cell i j) :=
    Z.int_uy hi hj hp (by fun_prop)
  have h5 : IntegrableOn (fun z => S.e i j z * (P.c i j * Z.u i j z - ev (jl i j) z))
      (P.cell i j) := Sol.int_cont (P := P) (by fun_prop)
  refine IntegrableOn.congr_fun_ae ((((h1.add h2).add h3).add h4).add h5)
    (P.ae_cell fun z hz => ?_)
  have h := Z.eq i hi j hj hp z hz
  simp only [dual] at h
  simp only [Pi.add_apply, ha]
  linear_combination (S.e i j z) * h

/-- The integrand of `partsDual` has a finite integral on a cell of the plate. Inside the cell it
equals `a ∇z_h · ∇u + z_h (c u − f)`, by the equation of the plate. -/
lemma intDual (S : P.Sol) (hi : i < P.N) (hj : j < P.M)
    (hp : P.inside i j) :
    IntegrableOn (fun z => ev (dx (zh i j)) z * (P.a i j * S.ux i j z) +
      ev (dy (zh i j)) z * (P.a i j * S.uy i j z) +
      ev (zh i j) z * (P.a i j * S.uxx i j z + P.a i j * S.uyy i j z)) (P.cell i j) := by
  have cu := S.cu i hi j hj hp
  set a : ℝ := ((P.a i j : ℚ) : ℝ) with ha
  have h1 : IntegrableOn (fun z => S.ux i j z * (a * ev (dx (zh i j)) z)) (P.cell i j) :=
    S.int_ux hi hj hp (by fun_prop)
  have h2 : IntegrableOn (fun z => S.uy i j z * (a * ev (dy (zh i j)) z)) (P.cell i j) :=
    S.int_uy hi hj hp (by fun_prop)
  have h3 : IntegrableOn (fun z => ev (zh i j) z * (P.c i j * S.u i j z - ev (P.f i j) z))
      (P.cell i j) := Sol.int_cont (P := P) (by fun_prop)
  refine IntegrableOn.congr_fun_ae ((h1.add h2).add h3) (P.ae_cell fun z hz => ?_)
  have h := S.eq i hi j hj hp z hz
  simp only [Pi.add_apply, ha]
  linear_combination (ev (zh i j) z) * h

/-- The energy product `cross` has a finite integral on a cell of the plate. -/
lemma intCross (S : P.Sol) (Z : (P.dual jl zh tx ty).Sol) (hi : i < P.N) (hj : j < P.M)
    (hp : P.inside i j) : IntegrableOn (cross S Z i j) (P.cell i j) := by
  have cE := S.contE hi hj hp
  have cZ : ContinuousOn (Z.u i j) (P.cell i j) := Z.cu i hi j hj hp
  set a : ℝ := ((P.a i j : ℚ) : ℝ) with ha
  have zx : ContinuousOn (Z.ux i j) (P.cell i j \ P.crn i j) := Z.cux i hi j hj hp
  have zy : ContinuousOn (Z.uy i j) (P.cell i j \ P.crn i j) := Z.cuy i hi j hj hp
  have zx2 : IntegrableOn (fun z => Z.ux i j z ^ 2) (P.cell i j) := Z.int_ux2 hi hj hp
  have zy2 : IntegrableOn (fun z => Z.uy i j z ^ 2) (P.cell i j) := Z.int_uy2 hi hj hp
  have h1 := (P.int_mul_slopes (S.cux i hi j hj hp) zx (S.int_ux2 hi hj hp) zx2).const_mul a
  have h2 := (P.int_mul_slopes (S.cuy i hi j hj hp) zy (S.int_uy2 hi hj hp) zy2).const_mul a
  have h3 : IntegrableOn (fun z => S.ux i j z * -(a * ev (dx (zh i j)) z)) (P.cell i j) :=
    S.int_ux hi hj hp (by fun_prop)
  have h4 : IntegrableOn (fun z => S.uy i j z * -(a * ev (dy (zh i j)) z)) (P.cell i j) :=
    S.int_uy hi hj hp (by fun_prop)
  have h5 : IntegrableOn (fun z => Z.ux i j z * -(a * ev (dx (P.uh i j)) z)) (P.cell i j) :=
    Z.int_ux hi hj hp (by fun_prop)
  have h6 : IntegrableOn (fun z => Z.uy i j z * -(a * ev (dy (P.uh i j)) z)) (P.cell i j) :=
    Z.int_uy hi hj hp (by fun_prop)
  have h7 : IntegrableOn (fun z => a * (ev (dx (P.uh i j)) z * ev (dx (zh i j)) z +
      ev (dy (P.uh i j)) z * ev (dy (zh i j)) z) +
      P.c i j * (S.e i j z * (Z.u i j z - ev (zh i j) z))) (P.cell i j) :=
    Sol.int_cont (P := P) (by fun_prop)
  refine IntegrableOn.congr_fun ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7)
    (fun z _ => ?_) measurableSet_Icc
  simp only [cross, Sol.e, Pi.add_apply, ha]
  ring

/-- Integration by parts for the error `u − u_h` against the flow `a ∇z` of the dual solution. -/
noncomputable def partsErr (hf : P.Facts) (S : P.Sol) (Z : (P.dual jl zh tx ty).Sol) :
    P.Parts where
  w i j := S.e i j
  wx i j z := S.ux i j z - ev (dx (P.uh i j)) z
  wy i j z := S.uy i j z - ev (dy (P.uh i j)) z
  px i j z := P.a i j * Z.ux i j z
  pxx i j z := P.a i j * Z.uxx i j z
  pxy i j z := P.a i j * Z.uxy i j z
  py i j z := P.a i j * Z.uy i j z
  pyx i j z := P.a i j * Z.uyx i j z
  pyy i j z := P.a i j * Z.uyy i j z
  dw i hi j hj hp z hz := S.hasFDerivAt_e hi hj hp hz
  dpx i hi j hj hp z hz := ((Z.dux i hi j hj hp z hz).const_mul (P.a i j : ℝ)).congr_fderiv
    (by ext <;> simp)
  dpy i hi j hj hp z hz := ((Z.duy i hi j hj hp z hz).const_mul (P.a i j : ℝ)).congr_fderiv
    (by ext <;> simp)
  cw i hi j hj hp := S.contE hi hj hp
  cpx i hi j hj hp := continuous_const.continuousOn.mul
    (Z.cux i hi j hj hp : ContinuousOn (Z.ux i j) (P.cell i j \ P.crn i j))
  cpy i hi j hj hp := continuous_const.continuousOn.mul
    (Z.cuy i hi j hj hp : ContinuousOn (Z.uy i j) (P.cell i j \ P.crn i j))
  intF i hi j hj hp := intErr S Z hi hj hp
  domX i hi j hj hp := by
    obtain ⟨E, hE⟩ := S.e_bound hi hj hp
    obtain ⟨C, β, hβ, nx, -⟩ := Z.near i hi j hj hp
    obtain ⟨g, ig, b⟩ := dominate (s := P.cell i j) Prod.snd (a := P.a i j)
      (r := fun _ => 0) (R := 0) (by exact_mod_cast hf.y_lt j hj) hβ hE (fun _ _ => by simp) nx
    exact ⟨g, ig, fun z hz ht => by simpa using b z hz ht⟩
  domY i hi j hj hp := by
    obtain ⟨E, hE⟩ := S.e_bound hi hj hp
    obtain ⟨C, β, hβ, -, ny⟩ := Z.near i hi j hj hp
    obtain ⟨g, ig, b⟩ := dominate (s := P.cell i j) Prod.fst (a := P.a i j)
      (r := fun _ => 0) (R := 0) (by exact_mod_cast hf.x_lt i hi) hβ hE (fun _ _ => by simp) ny
    exact ⟨g, ig, fun z hz ht => by simpa using b z hz ht⟩
  matchY i hi j hj hp ho t ht := by
    obtain ⟨m1, -⟩ := S.matchY i hi j hj hp ho t ht
    obtain ⟨-, m2⟩ := Z.matchY i hi j hj hp ho t ht
    simp only [dual] at m2
    simp only [Sol.e, m1, hf.uhY i hi j hj hp ho t, m2]
  matchX i hi j hj hp ho t ht := by
    obtain ⟨m1, -⟩ := S.matchX i hi j hj hp ho t ht
    obtain ⟨-, m2⟩ := Z.matchX i hi j hj hp ho t ht
    simp only [dual] at m2
    simp only [Sol.e, m1, hf.uhX i hi j hj hp ho t, m2]
  edgeT i hi j hj hp ho t ht := by
    cases hb : P.insY i (j + 1)
    · simp [Sol.e, (S.edgeT i hi j hj hp ho t ht).1 hb, hf.topD i hi j hj hp ho hb t]
    · have := (Z.edgeT i hi j hj hp ho t ht).2 (by simpa [dual] using hb)
      simp only [dual] at this
      simp [this]
  edgeB i hi j hj hp ho t ht := by
    cases hb : P.insY i j
    · simp [Sol.e, (S.edgeB i hi j hj hp ho t ht).1 hb, hf.botD i hi j hj hp ho hb t]
    · have := (Z.edgeB i hi j hj hp ho t ht).2 (by simpa [dual] using hb)
      simp only [dual] at this
      simp [this]
  edgeR i hi j hj hp ho t ht := by
    cases hb : P.insX (i + 1) j
    · simp [Sol.e, (S.edgeR i hi j hj hp ho t ht).1 hb, hf.rightD i hi j hj hp ho hb t]
    · have := (Z.edgeR i hi j hj hp ho t ht).2 (by simpa [dual] using hb)
      simp only [dual] at this
      simp [this]
  edgeL i hi j hj hp ho t ht := by
    cases hb : P.insX i j
    · simp [Sol.e, (S.edgeL i hi j hj hp ho t ht).1 hb, hf.leftD i hi j hj hp ho hb t]
    · have := (Z.edgeL i hi j hj hp ho t ht).2 (by simpa [dual] using hb)
      simp only [dual] at this
      simp [this]

/-- Integration by parts for the dual finite element solution `z_h` against the flow `a ∇u`. -/
noncomputable def partsDual (hd : (P.dual jl zh tx ty).Facts) (S : P.Sol) : P.Parts where
  w i j := ev (zh i j)
  wx i j := ev (dx (zh i j))
  wy i j := ev (dy (zh i j))
  px i j z := P.a i j * S.ux i j z
  pxx i j z := P.a i j * S.uxx i j z
  pxy i j z := P.a i j * S.uxy i j z
  py i j z := P.a i j * S.uy i j z
  pyx i j z := P.a i j * S.uyx i j z
  pyy i j z := P.a i j * S.uyy i j z
  dw i _ j _ _ z _ := hasFDerivAt_ev (zh i j) z
  dpx i hi j hj hp z hz := ((S.dux i hi j hj hp z hz).const_mul (P.a i j : ℝ)).congr_fderiv
    (by ext <;> simp)
  dpy i hi j hj hp z hz := ((S.duy i hi j hj hp z hz).const_mul (P.a i j : ℝ)).congr_fderiv
    (by ext <;> simp)
  cw i _ j _ _ := (continuous_ev _).continuousOn
  cpx i hi j hj hp := continuous_const.continuousOn.mul (S.cux i hi j hj hp)
  cpy i hi j hj hp := continuous_const.continuousOn.mul (S.cuy i hi j hj hp)
  intF i hi j hj hp := intDual S hi hj hp
  domX i hi j hj hp := by
    obtain ⟨E, hE⟩ := Sol.poly_bound (P := P) (zh i j) i j
    obtain ⟨C, β, hβ, nx, -⟩ := S.near i hi j hj hp
    obtain ⟨g, ig, b⟩ := dominate (s := P.cell i j) Prod.snd (a := P.a i j)
      (r := fun _ => 0) (R := 0) (by exact_mod_cast hd.y_lt j hj) hβ hE (fun _ _ => by simp) nx
    exact ⟨g, ig, fun z hz ht => by simpa using b z hz ht⟩
  domY i hi j hj hp := by
    obtain ⟨E, hE⟩ := Sol.poly_bound (P := P) (zh i j) i j
    obtain ⟨C, β, hβ, -, ny⟩ := S.near i hi j hj hp
    obtain ⟨g, ig, b⟩ := dominate (s := P.cell i j) Prod.fst (a := P.a i j)
      (r := fun _ => 0) (R := 0) (by exact_mod_cast hd.x_lt i hi) hβ hE (fun _ _ => by simp) ny
    exact ⟨g, ig, fun z hz ht => by simpa using b z hz ht⟩
  matchY i hi j hj hp ho t ht := by
    have m1 := hd.uhY i hi j hj hp ho t
    simp only [dual] at m1
    rw [m1, (S.matchY i hi j hj hp ho t ht).2]
  matchX i hi j hj hp ho t ht := by
    have m1 := hd.uhX i hi j hj hp ho t
    simp only [dual] at m1
    rw [m1, (S.matchX i hi j hj hp ho t ht).2]
  edgeT i hi j hj hp ho t ht := by
    cases hb : P.insY i (j + 1)
    · have := hd.topD i hi j hj hp ho (by simpa [dual] using hb) t
      simp only [dual, ev_nil] at this
      simp [this]
    · simp [(S.edgeT i hi j hj hp ho t ht).2 hb]
  edgeB i hi j hj hp ho t ht := by
    cases hb : P.insY i j
    · have := hd.botD i hi j hj hp ho (by simpa [dual] using hb) t
      simp only [dual, ev_nil] at this
      simp [this]
    · simp [(S.edgeB i hi j hj hp ho t ht).2 hb]
  edgeR i hi j hj hp ho t ht := by
    cases hb : P.insX (i + 1) j
    · have := hd.rightD i hi j hj hp ho (by simpa [dual] using hb) t
      simp only [dual, ev_nil] at this
      simp [this]
    · simp [(S.edgeR i hi j hj hp ho t ht).2 hb]
  edgeL i hi j hj hp ho t ht := by
    cases hb : P.insX i j
    · have := hd.leftD i hi j hj hp ho (by simpa [dual] using hb) t
      simp only [dual, ev_nil] at this
      simp [this]
    · simp [(S.edgeL i hi j hj hp ho t ht).2 hb]

/-! ### The bound -/

/-- On one cell: `∫ j u = ∫ (polynomial of J_h) + ∫ cross + (two terms that sum to 0)`. -/
lemma cell_goal (hf : P.Facts) (hd : (P.dual jl zh tx ty).Facts) (S : P.Sol)
    (Z : (P.dual jl zh tx ty).Sol) (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    ∫ z in P.cell i j, ev (jl i j) z * S.u i j z =
      (∫ z in P.cell i j, ev (P.goalPoly jl zh i j) z) + (∫ z in P.cell i j, cross S Z i j z) +
        (∫ z in P.cell i j, (partsDual hd S).F i j z) -
          ∫ z in P.cell i j, (partsErr hf S Z).F i j z := by
  have hm : MeasurableSet (P.cell i j) := measurableSet_Icc
  have point : ∀ z ∈ P.inner i j, ev (jl i j) z * S.u i j z =
      ev (P.goalPoly jl zh i j) z + cross S Z i j z + (partsDual hd S).F i j z -
        (partsErr hf S Z).F i j z := by
    intro z hz
    have h1 : -(P.a i j : ℝ) * (Z.uxx i j z + Z.uyy i j z) + P.c i j * Z.u i j z =
        ev (jl i j) z := Z.eq i hi j hj hp z hz
    have h2 := S.eq i hi j hj hp z hz
    simp only [ev_goalPoly, cross, Parts.F, partsErr, partsDual, Sol.e]
    linear_combination (-(S.u i j z - ev (P.uh i j) z)) * h1 + ev (zh i j) z * h2
  have iG : IntegrableOn (ev (P.goalPoly jl zh i j)) (P.cell i j) :=
    (continuous_ev _).continuousOn.integrableOn_compact isCompact_Icc
  have iX : IntegrableOn (cross S Z i j) (P.cell i j) := intCross S Z hi hj hp
  have i2 : IntegrableOn ((partsDual hd S).F i j) (P.cell i j) :=
    (partsDual hd S).intF i hi j hj hp
  have i1 : IntegrableOn ((partsErr hf S Z).F i j) (P.cell i j) :=
    (partsErr hf S Z).intF i hi j hj hp
  have e1 := integral_sub ((iG.add iX).add i2) i1
  have e2 := integral_add (iG.add iX) i2
  have e3 := integral_add iG iX
  simp only [Pi.add_apply] at e1 e2 e3
  rw [integral_congr_ae (P.ae_cell point), e1, e2, e3]

/-- **`∫ j u` is `J_h` plus the energy product of the two errors**, over the cells of the
plate. -/
lemma sum_goal (hf : P.Facts) (hd : (P.dual jl zh tx ty).Facts) (S : P.Sol)
    (Z : (P.dual jl zh tx ty).Sol) :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
      (if P.inside i j then ∫ z in P.cell i j, ev (jl i j) z * S.u i j z else 0) =
      (P.goalVal jl zh : ℝ) + ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
        (if P.inside i j then ∫ z in P.cell i j, cross S Z i j z else 0) := by
  have e : ∀ i ∈ Finset.range P.N, ∀ j ∈ Finset.range P.M,
      (if P.inside i j then ∫ z in P.cell i j, ev (jl i j) z * S.u i j z else 0) =
        (if P.inside i j then ∫ z in P.cell i j, ev (P.goalPoly jl zh i j) z else 0) +
          (if P.inside i j then ∫ z in P.cell i j, cross S Z i j z else 0) +
          (if P.inside i j then ∫ z in P.cell i j, (partsDual hd S).F i j z else 0) -
          (if P.inside i j then ∫ z in P.cell i j, (partsErr hf S Z).F i j z else 0) := by
    intro i hi j hj
    split_ifs with hp
    · exact cell_goal hf hd S Z (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hp
    · simp
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => e i hi j hj]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [(partsDual hd S).sum_zero hf, (partsErr hf S Z).sum_zero hf]
  have hG : ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
      (if P.inside i j then ∫ z in P.cell i j, ev (P.goalPoly jl zh i j) z else 0) =
        (P.goalVal jl zh : ℝ) := by
    simp only [goalVal, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    cases P.inside i j
    · simp
    · simp only [↓reduceIte]
      exact integral_rect _ (hf.x_lt i (Finset.mem_range.1 hi)).le
        (hf.y_lt j (Finset.mem_range.1 hj)).le
  rw [hG]
  ring

/-- The energy density of the error `u − u_h` on cell `(i, j)`. -/
noncomputable def errE (S : P.Sol) (i j : ℕ) (z : ℝ × ℝ) : ℝ :=
  (P.a i j : ℝ) * ((S.ux i j z - ev (dx (P.uh i j)) z) ^ 2 +
    (S.uy i j z - ev (dy (P.uh i j)) z) ^ 2) + P.c i j * (S.u i j z - ev (P.uh i j) z) ^ 2

/-- The energy density of the dual error `z − z_h` on cell `(i, j)`. -/
noncomputable def dualE (Z : (P.dual jl zh tx ty).Sol) (i j : ℕ) (z : ℝ × ℝ) : ℝ :=
  (P.a i j : ℝ) * ((Z.ux i j z - ev (dx (zh i j)) z) ^ 2 +
    (Z.uy i j z - ev (dy (zh i j)) z) ^ 2) + P.c i j * (Z.u i j z - ev (zh i j) z) ^ 2

/-- For every `s`, `0 ≤ E(e + s d)` on one cell, written out:
`0 ≤ ∫ E(e) + 2 s ∫ cross + s² ∫ E(d)`. -/
lemma cell_quad (hf : P.Facts) (S : P.Sol) (Z : (P.dual jl zh tx ty).Sol) (hi : i < P.N)
    (hj : j < P.M) (hp : P.inside i j) (s : ℝ) :
    0 ≤ S.energy i j + 2 * s * (∫ z in P.cell i j, cross S Z i j z) + s ^ 2 * Z.energy i j := by
  have hm : MeasurableSet (P.cell i j) := measurableSet_Icc
  have ha : (0 : ℝ) < P.a i j := by exact_mod_cast hf.a_pos i hi j hj hp
  have hc : (0 : ℝ) ≤ P.c i j := by exact_mod_cast hf.c_nonneg i hi j hj hp
  have eE : S.energy i j = ∫ z in P.cell i j, errE S i j z := rfl
  have eD : Z.energy i j = ∫ z in P.cell i j, dualE Z i j z := rfl
  have iE : IntegrableOn (errE S i j) (P.cell i j) := S.intE hi hj hp
  have iD : IntegrableOn (dualE Z i j) (P.cell i j) := Z.intE hi hj hp
  have iX : IntegrableOn (cross S Z i j) (P.cell i j) := intCross S Z hi hj hp
  have e1 := integral_add iE (iX.const_mul (2 * s))
  have e2 := integral_add (iE.add (iX.const_mul (2 * s))) (iD.const_mul (s ^ 2))
  simp only [Pi.add_apply] at e1 e2
  rw [eE, eD, ← integral_const_mul, ← integral_const_mul, ← e1, ← e2]
  refine setIntegral_nonneg hm fun z _ => ?_
  have e : errE S i j z + 2 * s * cross S Z i j z + s ^ 2 * dualE Z i j z =
      P.a i j * (((S.ux i j z - ev (dx (P.uh i j)) z) + s * (Z.ux i j z - ev (dx (zh i j)) z)) ^ 2
        + ((S.uy i j z - ev (dy (P.uh i j)) z) + s * (Z.uy i j z - ev (dy (zh i j)) z)) ^ 2) +
      P.c i j * ((S.u i j z - ev (P.uh i j) z) + s * (Z.u i j z - ev (zh i j) z)) ^ 2 := by
    simp only [errE, dualE, cross]
    ring
  rw [e]
  positivity

/-- **The quantity of interest lies within `η η*` of `J_h`**: for every exact solution `u` of the
plate and every exact solution `z` of the dual plate, `(Σ ∫ j u − J_h)² ≤ η² η*²`, the sum over
the cells of the plate. -/
theorem goal_le (hf : P.Facts) (hd : (P.dual jl zh tx ty).Facts) (S : P.Sol)
    (Z : (P.dual jl zh tx ty).Sol) :
    ((∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
        (if P.inside i j then ∫ z in P.cell i j, ev (jl i j) z * S.u i j z else 0)) -
        P.goalVal jl zh) ^ 2 ≤
      (P.eta2 : ℝ) * (P.dual jl zh tx ty).eta2 := by
  rw [sum_goal hf hd S Z, add_sub_cancel_left]
  set X := ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
    (if P.inside i j then ∫ z in P.cell i j, cross S Z i j z else 0)
  set A := ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
    (if P.inside i j then S.energy i j else 0)
  set D := ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
    (if P.inside i j then Z.energy i j else 0)
  have hq : ∀ s : ℝ, 0 ≤ D * (s * s) + 2 * X * s + A := by
    intro s
    have h0 : 0 ≤ ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
        ((if P.inside i j then S.energy i j else 0) +
          2 * s * (if P.inside i j then ∫ z in P.cell i j, cross S Z i j z else 0) +
          s ^ 2 * (if P.inside i j then Z.energy i j else 0)) :=
      Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => by
        split_ifs with hp
        · exact cell_quad hf S Z (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hp s
        · simp
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h0
    linarith
  have hdisc := discrim_le_zero hq
  simp only [discrim] at hdisc
  have hA0 : 0 ≤ A := by simpa using hq 0
  have hD0 : 0 ≤ D := by
    have h1 := hq 1
    have h2 := hq (-1)
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg X]
  have hA := S.energy_le hf
  have hD := Z.energy_le hd
  have hX : X ^ 2 ≤ A * D := by nlinarith
  calc X ^ 2 ≤ A * D := hX
    _ ≤ (P.eta2 : ℝ) * (P.dual jl zh tx ty).eta2 :=
        mul_le_mul hA hD hD0 (hA0.trans hA)

end Plate

end Hypercircle2

end Englib
