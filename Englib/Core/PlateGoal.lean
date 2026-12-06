/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Hypercircle2

/-!
# A guaranteed range for a quantity of interest on a plate

`Core.Hypercircle2` bounds the energy of the error of a finite element solution on a plate. In
two dimensions that says nothing about the error at one point. Engineers often want one number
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

The exact dual solution `z` must exist in the sense of `Plate.Sol` (smooth inside each cell,
matching across cell edges). Where it does not, the result says nothing, as for the energy bound.
-/

open Set MeasureTheory

namespace Englib

namespace Hypercircle2

open Poly2

namespace Plate

variable {P : Plate}

/-! ### Integration by parts over the grid -/

/-- Per-cell data for integrating by parts: a function `w` and a flow `(px, py)` on each cell,
with their first derivatives. Across each inner edge, `w` times the flow across the edge is the
same on both sides; on each side on the boundary of the plate it is 0 (either `w = 0` or no
flow). Only the cells of the plate count. -/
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
  dw : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z ∈ P.cell i j, HasFDerivAt (w i j)
    (wx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ + wy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  dpx : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z ∈ P.cell i j, HasFDerivAt (px i j)
    (pxx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ + pxy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  dpy : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z ∈ P.cell i j, HasFDerivAt (py i j)
    (pyx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ + pyy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  cont : ∀ i < P.N, ∀ j < P.M, P.inside i j → ContinuousOn (fun z => wx i j z * px i j z +
    wy i j z * py i j z + w i j z * (pxx i j z + pyy i j z)) (P.cell i j)
  matchY : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openT i j →
    ∀ t ∈ uIcc (P.x i : ℝ) (P.x (i + 1)),
    w i j (t, P.y (j + 1)) * py i j (t, P.y (j + 1)) =
      w i (j + 1) (t, P.y (j + 1)) * py i (j + 1) (t, P.y (j + 1))
  matchX : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openR i j →
    ∀ t ∈ uIcc (P.y j : ℝ) (P.y (j + 1)),
    w i j (P.x (i + 1), t) * px i j (P.x (i + 1), t) =
      w (i + 1) j (P.x (i + 1), t) * px (i + 1) j (P.x (i + 1), t)
  edgeT : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openT i j = false →
    ∀ t ∈ uIcc (P.x i : ℝ) (P.x (i + 1)), w i j (t, P.y (j + 1)) * py i j (t, P.y (j + 1)) = 0
  edgeB : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openB i j = false →
    ∀ t ∈ uIcc (P.x i : ℝ) (P.x (i + 1)), w i j (t, P.y j) * py i j (t, P.y j) = 0
  edgeR : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openR i j = false →
    ∀ t ∈ uIcc (P.y j : ℝ) (P.y (j + 1)), w i j (P.x (i + 1), t) * px i j (P.x (i + 1), t) = 0
  edgeL : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openL i j = false →
    ∀ t ∈ uIcc (P.y j : ℝ) (P.y (j + 1)), w i j (P.x i, t) * px i j (P.x i, t) = 0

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

/-- **Divergence theorem on one cell.** -/
lemma integral_F (hf : P.Facts) {i j : ℕ} (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    ∫ z in P.cell i j, Q.F i j z = (Q.top i j - Q.bot i j) + (Q.rgt i j - Q.lft i j) := by
  have hle : ((P.x i : ℝ), (P.y j : ℝ)) ≤ ((P.x (i + 1) : ℝ), (P.y (j + 1) : ℝ)) :=
    Prod.mk_le_mk.2 ⟨by exact_mod_cast (hf.x_lt i hi).le, by exact_mod_cast (hf.y_lt j hj).le⟩
  have int : ∀ z ∈ Ioo (P.x i : ℝ) (P.x (i + 1)) ×ˢ Ioo (P.y j : ℝ) (P.y (j + 1)),
      z ∈ P.cell i j :=
    fun z hz => ⟨Prod.mk_le_mk.2 ⟨hz.1.1.le, hz.2.1.le⟩, Prod.mk_le_mk.2 ⟨hz.1.2.le, hz.2.2.le⟩⟩
  have cw : ContinuousOn (Q.w i j) (P.cell i j) :=
    fun z hz => (Q.dw i hi j hj hp z hz).continuousAt.continuousWithinAt
  have cpx : ContinuousOn (Q.px i j) (P.cell i j) :=
    fun z hz => (Q.dpx i hi j hj hp z hz).continuousAt.continuousWithinAt
  have cpy : ContinuousOn (Q.py i j) (P.cell i j) :=
    fun z hz => (Q.dpy i hi j hj hp z hz).continuousAt.continuousWithinAt
  set W := fun z => Q.wx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Q.wy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ
  set X := fun z => Q.pxx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Q.pxy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ
  set Y := fun z => Q.pyx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Q.pyy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ
  have key : ∀ z ∈ P.cell i j,
      (Q.w i j z • X z + Q.px i j z • W z) (1, 0) +
        (Q.w i j z • Y z + Q.py i j z • W z) (0, 1) = Q.F i j z := by
    intro z _
    simp only [W, X, Y, F, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, smul_add]
    ring
  have hint : IntegrableOn (fun z => (Q.w i j z • X z + Q.px i j z • W z) (1, 0) +
      (Q.w i j z • Y z + Q.py i j z • W z) (0, 1)) (P.cell i j) :=
    (Q.cont i hi j hj hp).integrableOn_compact isCompact_Icc |>.congr_fun
      (fun z hz => (key z hz).symm) measurableSet_Icc
  have hd := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun z => Q.w i j z * Q.px i j z) (fun z => Q.w i j z * Q.py i j z)
    (fun z => Q.w i j z • X z + Q.px i j z • W z)
    (fun z => Q.w i j z • Y z + Q.py i j z • W z) _ _ hle
    (cw.mul cpx) (cw.mul cpy)
    (fun z hz => (Q.dw i hi j hj hp z (int z hz)).mul (Q.dpx i hi j hj hp z (int z hz)))
    (fun z hz => (Q.dw i hi j hj hp z (int z hz)).mul (Q.dpy i hi j hj hp z (int z hz))) hint
  unfold cell at key
  unfold cell
  rw [← setIntegral_congr_fun measurableSet_Icc key]
  refine hd.trans ?_
  simp only [top, bot, rgt, lft]
  ring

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
    · exact intervalIntegral.integral_congr fun t ht =>
        Q.matchX i (by omega) j hj hp (by simp [openR, h, hq]) t ht
    · exact Sol.int_zero fun t ht => Q.edgeR i hi j hj hp ho t ht
    · exact Sol.int_zero fun t ht => Q.edgeL i hi j hj hp ho t ht
  · have hi := Finset.mem_range.1 hi
    refine Sol.tele2 (fun j => P.inside i j) _ _ P.M (fun j h hp hq => ?_)
      (fun j hj hp ho => ?_) (fun j hj hp ho => ?_)
    · exact intervalIntegral.integral_congr fun t ht =>
        Q.matchY i hi j (by omega) hp (by simp [openT, h, hq]) t ht
    · exact Sol.int_zero fun t ht => Q.edgeT i hi j hj hp ho t ht
    · exact Sol.int_zero fun t ht => Q.edgeB i hi j hj hp ho t ht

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
  cont i hi j hj hp := by
    have := S.continuousOn_u hi hj hp
    have := S.continuousOn_ux hi hj hp
    have := S.continuousOn_uy hi hj hp
    have : ContinuousOn (Z.ux i j) (P.cell i j) := Z.continuousOn_ux hi hj hp
    have : ContinuousOn (Z.uy i j) (P.cell i j) := Z.continuousOn_uy hi hj hp
    have : ContinuousOn (Z.uxx i j) (P.cell i j) := Z.cxx i hi j hj hp
    have : ContinuousOn (Z.uyy i j) (P.cell i j) := Z.cyy i hi j hj hp
    simp only [Sol.e]
    fun_prop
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
  cont i hi j hj hp := by
    have := S.continuousOn_ux hi hj hp
    have := S.continuousOn_uy hi hj hp
    have := S.cxx i hi j hj hp
    have := S.cyy i hi j hj hp
    fun_prop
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

/-- The energy product of the error `u − u_h` and the dual error `z − z_h` on cell `(i, j)`:
`a ∇(u − u_h) · ∇(z − z_h) + c (u − u_h) (z − z_h)`. -/
noncomputable def cross (S : P.Sol) (Z : (P.dual jl zh tx ty).Sol) (i j : ℕ) (z : ℝ × ℝ) : ℝ :=
  P.a i j * ((S.ux i j z - ev (dx (P.uh i j)) z) * (Z.ux i j z - ev (dx (zh i j)) z) +
    (S.uy i j z - ev (dy (P.uh i j)) z) * (Z.uy i j z - ev (dy (zh i j)) z)) +
  P.c i j * ((S.u i j z - ev (P.uh i j) z) * (Z.u i j z - ev (zh i j) z))

variable {i j : ℕ}

/-- On one cell: `∫ j u = ∫ (polynomial of J_h) + ∫ cross + (two terms that sum to 0)`. -/
lemma cell_goal (hf : P.Facts) (hd : (P.dual jl zh tx ty).Facts) (S : P.Sol)
    (Z : (P.dual jl zh tx ty).Sol) (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    ∫ z in P.cell i j, ev (jl i j) z * S.u i j z =
      (∫ z in P.cell i j, ev (P.goalPoly jl zh i j) z) + (∫ z in P.cell i j, cross S Z i j z) +
        (∫ z in P.cell i j, (partsDual hd S).F i j z) -
          ∫ z in P.cell i j, (partsErr hf S Z).F i j z := by
  have hm : MeasurableSet (P.cell i j) := measurableSet_Icc
  have point : EqOn (fun z => ev (jl i j) z * S.u i j z)
      (fun z => ev (P.goalPoly jl zh i j) z + cross S Z i j z + (partsDual hd S).F i j z -
        (partsErr hf S Z).F i j z) (P.cell i j) := by
    intro z hz
    have h1 : -(P.a i j : ℝ) * (Z.uxx i j z + Z.uyy i j z) + P.c i j * Z.u i j z =
        ev (jl i j) z := Z.eq i hi j hj hp z hz
    have h2 := S.eq i hi j hj hp z hz
    simp only [ev_goalPoly, cross, Parts.F, partsErr, partsDual, Sol.e]
    linear_combination (-(S.u i j z - ev (P.uh i j) z)) * h1 + ev (zh i j) z * h2
  have := S.continuousOn_u hi hj hp
  have := S.continuousOn_ux hi hj hp
  have := S.continuousOn_uy hi hj hp
  have : ContinuousOn (Z.u i j) (P.cell i j) := Z.continuousOn_u hi hj hp
  have : ContinuousOn (Z.ux i j) (P.cell i j) := Z.continuousOn_ux hi hj hp
  have : ContinuousOn (Z.uy i j) (P.cell i j) := Z.continuousOn_uy hi hj hp
  have iG : IntegrableOn (ev (P.goalPoly jl zh i j)) (P.cell i j) :=
    (continuous_ev _).continuousOn.integrableOn_compact isCompact_Icc
  have iX : IntegrableOn (cross S Z i j) (P.cell i j) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    unfold cross
    fun_prop
  have i2 : IntegrableOn ((partsDual hd S).F i j) (P.cell i j) :=
    ((partsDual hd S).cont i hi j hj hp).integrableOn_compact isCompact_Icc
  have i1 : IntegrableOn ((partsErr hf S Z).F i j) (P.cell i j) :=
    ((partsErr hf S Z).cont i hi j hj hp).integrableOn_compact isCompact_Icc
  have e1 := integral_sub ((iG.add iX).add i2) i1
  have e2 := integral_add (iG.add iX) i2
  have e3 := integral_add iG iX
  simp only [Pi.add_apply] at e1 e2 e3
  rw [setIntegral_congr_fun hm point, e1, e2, e3]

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
  have := S.continuousOn_u hi hj hp
  have := S.continuousOn_ux hi hj hp
  have := S.continuousOn_uy hi hj hp
  have : ContinuousOn (Z.u i j) (P.cell i j) := Z.continuousOn_u hi hj hp
  have : ContinuousOn (Z.ux i j) (P.cell i j) := Z.continuousOn_ux hi hj hp
  have : ContinuousOn (Z.uy i j) (P.cell i j) := Z.continuousOn_uy hi hj hp
  have eE : S.energy i j = ∫ z in P.cell i j, errE S i j z := rfl
  have eD : Z.energy i j = ∫ z in P.cell i j, dualE Z i j z := rfl
  have iE : IntegrableOn (errE S i j) (P.cell i j) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by unfold errE; fun_prop)
  have cD : ContinuousOn (dualE Z i j) (P.cell i j) := by
    have zu : ContinuousOn (Z.u i j) (P.cell i j) := Z.continuousOn_u hi hj hp
    have zx : ContinuousOn (Z.ux i j) (P.cell i j) := Z.continuousOn_ux hi hj hp
    have zy : ContinuousOn (Z.uy i j) (P.cell i j) := Z.continuousOn_uy hi hj hp
    have c := fun p : List (List ℚ) => (continuous_ev p).continuousOn (s := P.cell i j)
    exact (continuous_const.continuousOn.mul (((zx.sub (c _)).pow 2).add
      ((zy.sub (c _)).pow 2))).add (continuous_const.continuousOn.mul ((zu.sub (c _)).pow 2))
  have iD : IntegrableOn (dualE Z i j) (P.cell i j) := cD.integrableOn_compact isCompact_Icc
  have iX : IntegrableOn (cross S Z i j) (P.cell i j) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by unfold cross; fun_prop)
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
