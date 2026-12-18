/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cardiac electrophysiology test problems with exact solutions

Cardiac electrophysiology solvers integrate the monodomain or bidomain equations, partial
differential equations for the transmembrane voltage `V` coupled to ordinary differential
equations for the state `u` of the cells. To verify such a solver, Pathmanathan and Gray built
test problems with exact solutions (*Verification of computational models of cardiac
electro-physiology*, Int. J. Numer. Method. Biomed. Eng. 30 (2014) 525–544), published by the
U.S. Food and Drug Administration as a regulatory science tool: *Verification Test Problems
Cardiac Electrophysiology Modeling Software, Instructions For Use* (FDA/CDRH, 16 March 2023).

The monodomain equations, with zero stimulus (FDA 2023, Eqs. (1)–(3)):

  `χ (C_m ∂V/∂t + I_ion(u, V)) − ∇·(σ ∇V) = 0`,  `∂u/∂t = f(u, V)`,  `n·(σ ∇V) = 0` on the
  boundary,

with the three-variable cell model of Eqs. (11)–(12) (`w = u₁ + u₃ − V`):

  `f = (w² u₂² + ½ w u₂² (V − u₃), −w u₂³, 0)`,
  `I_ion = −(C_m / 2) w u₂² (V − u₃) + β (V − u₃) / χ`.

On the box `[0, 1]ᵈ`, with `σ = diag(s_j) / π²`, `F(x) = ∏ cos(k_j π x_j)` and any positive
`G(x)`, the exact solution is

  `V = √(1 + t) F`,  `u₁ = (1 + t) G + √(1 + t) F`,  `u₂ = 1 / ((1 + t) √G)`,  `u₃ = 0`,

provided `β = −Σ s_j k_j²`. The FDA problems take `χ = 3`, `C_m = 2`, `k = (1, 2, 3)`,
`s = (1.1, 1.2, 0.3)`, so `β = −1.1`, `−5.9`, `−8.6` in one, two and three dimensions
(`fda_beta_1d` … `fda_beta_3d`). Here every equation is **proved** for any `χ ≠ 0`, `C_m`, `k`,
`s` and `G > 0`, and for the bidomain equations (Eqs. (4)–(8)) with `σ_e = (1 − κ) σ_i / κ` and
`φ_e = −κ V + C(t)`, and for the bidomain-with-bath equations (Eqs. (4)–(10), FDA 2023,
Section 3.3), where the tissue `[0, 1]` (along `x₁`) lies between two bath slabs `[−1, 0]` and
`[1, 2]`.

## Main definitions

* `CardiacTestProblems.f₁`, `f₂`, `iIon`: the cell model, Eqs. (11)–(12).
* `CardiacTestProblems.F`, `V`, `u₁`, `u₂`, `φe`: the exact solution.
* `CardiacTestProblems.beta k s`: `−Σ s_j k_j²`.

## Main statements

* `CardiacTestProblems.monodomain`: **Eq. (1) holds**, with the derivatives of `V`.
* `CardiacTestProblems.hasDerivAt_u₁`, `hasDerivAt_u₂`: **Eq. (2) holds**.
* `CardiacTestProblems.flux_zero`: **the boundary condition (3) holds** on every face.
* `CardiacTestProblems.bidomain_voltage`, `bidomain_extracellular`: **Eqs. (4) and (5) hold**.
* `CardiacTestProblems.initial`: the initial conditions of the FDA problems.
* `CardiacTestProblems.Bath.voltage`, `extracellular`, `hasDerivAt_u₁`, `hasDerivAt_u₂`,
  `bath_left`, `bath_right`, `continuous_left`, `continuous_right`, `current_left`,
  `current_right`, `flux_intra`, `edge_left`, `edge_right`, `initial`, `ground`: **the exact
  solution of the bidomain-with-bath problems satisfies Eqs. (4)–(10)**, the interface conditions,
  the initial conditions and the ground electrode variant.

## Implementation notes

Partial derivatives along `x_j` are derivatives of `y ↦ V(t, x with x_j := y)`. The solution is
smooth for `t > −1` and `G > 0`. These problems test the implementation of the equations, not
whether they model a heart: the cell model is not physiological (FDA 2023, Section 2), and no
claim about patients or devices follows. In the bath problems the solution depends on `x₁`
alone, so the equations are stated along `x₁` (the other derivatives are zero); `G` may depend on
every coordinate.

## Tags

cardiac electrophysiology, monodomain, bidomain, method of manufactured solutions, code
verification, exact solution

## Summary

- Contents: FDA cardiac electrophysiology test problems (monodomain and bidomain, 1D to 3D)
- Results: **the published exact solutions satisfy the equations, proved in any dimension**,
  with bath too

## Field

ANZSRC 2020 `400306`
-/

@[expose] public section

noncomputable section

open Real

namespace Englib

namespace CardiacTestProblems


/-- The rate of `u₁` in the cell model, Eq. (11) (FDA 2023): `w² u₂² + ½ w u₂² (V − u₃)` with
`w = u₁ + u₃ − V`. Not a physiological model. -/
def f₁ (u₁ u₂ u₃ V : ℝ) : ℝ :=
  (u₁ + u₃ - V) ^ 2 * u₂ ^ 2 + 1 / 2 * (u₁ + u₃ - V) * u₂ ^ 2 * (V - u₃)

/-- The rate of `u₂` in the cell model, Eq. (11): `−w u₂³`. (The rate of `u₃` is `0`.) -/
def f₂ (u₁ u₂ u₃ V : ℝ) : ℝ := -(u₁ + u₃ - V) * u₂ ^ 3

/-- The ionic current of the cell model, Eq. (12) (FDA 2023):
`−(C_m / 2) w u₂² (V − u₃) + β (V − u₃) / χ`, with a free parameter `β`. -/
def iIon (Cm χ β u₁ u₂ u₃ V : ℝ) : ℝ :=
  -(Cm / 2) * (u₁ + u₃ - V) * u₂ ^ 2 * (V - u₃) + β * (V - u₃) / χ

variable {d : ℕ}

/-- `F(x) = ∏ cos(k_j π x_j)` on `[0, 1]ᵈ`. -/
def F (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ := ∏ j, cos (k j * π * x j)

/-- The exact voltage `V(t, x) = √(1 + t) F(x)`. -/
def V (k : Fin d → ℕ) (t : ℝ) (x : Fin d → ℝ) : ℝ := √(1 + t) * F k x

/-- The exact `u₁(t, x) = (1 + t) G(x) + √(1 + t) F(x)`. -/
def u₁ (k : Fin d → ℕ) (G : (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 + t) * G x + √(1 + t) * F k x

/-- The exact `u₂(t, x) = (1 + t)⁻¹ G(x)^(−1/2)`. (`u₃ = 0`.) -/
def u₂ (G : (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ := 1 / ((1 + t) * √(G x))

/-- The parameter of the cell model that makes `V` exact: `β = −Σ s_j k_j²`. -/
def beta (k : Fin d → ℕ) (s : Fin d → ℝ) : ℝ := -∑ j, s j * (k j : ℝ) ^ 2

/-- The FDA one-dimensional problem: `k = 1`, `s = 1.1`, so `β = −1.1`. -/
theorem fda_beta_1d : beta ![1] ![11 / 10] = -11 / 10 := by
  simp [beta]; norm_num

/-- The FDA two-dimensional problem: `k = (1, 2)`, `s = (1.1, 1.2)`, so `β = −5.9`. -/
theorem fda_beta_2d : beta ![1, 2] ![11 / 10, 12 / 10] = -59 / 10 := by
  simp [beta, Fin.sum_univ_two]; norm_num

/-- The FDA three-dimensional problem: `k = (1, 2, 3)`, `s = (1.1, 1.2, 0.3)`, so `β = −8.6`. -/
theorem fda_beta_3d : beta ![1, 2, 3] ![11 / 10, 12 / 10, 3 / 10] = -86 / 10 := by
  simp [beta, Fin.sum_univ_three]; norm_num

/-- `F` with one coordinate changed: the factor of that coordinate times the others. -/
lemma F_update (k : Fin d → ℕ) (x : Fin d → ℝ) (j : Fin d) (y : ℝ) :
    F k (Function.update x j y) =
      cos (k j * π * y) * ∏ i ∈ Finset.univ.erase j, cos (k i * π * x i) := by
  unfold F
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma hasDerivAt_cos_affine (A c B y : ℝ) :
    HasDerivAt (fun y => A * cos (c * y) + B) (-(A * c * sin (c * y))) y :=
  (((hasDerivAt_id' y).const_mul c).cos.const_mul A).add_const B |>.congr_deriv (by ring)

lemma deriv_cos_affine (A c B : ℝ) :
    deriv (fun y => A * cos (c * y) + B) = fun y => -(A * c * sin (c * y)) :=
  funext fun y => (hasDerivAt_cos_affine A c B y).deriv

lemma deriv2_cos_affine (A c B y : ℝ) :
    deriv (deriv fun y => A * cos (c * y) + B) y = -c ^ 2 * (A * cos (c * y)) := by
  rw [deriv_cos_affine]
  exact (((hasDerivAt_id' y).const_mul c).sin.const_mul (A * c)).neg.congr_deriv (by ring) |>.deriv

/-- `V` along coordinate `j`, as `A cos(c y)`. -/
lemma V_update (k : Fin d → ℕ) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    (fun y => V k t (Function.update x j y)) = fun y =>
      (√(1 + t) * ∏ i ∈ Finset.univ.erase j, cos (k i * π * x i)) * cos (k j * π * y) + 0 := by
  funext y
  rw [V, F_update]
  ring

lemma V_eq (k : Fin d → ℕ) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    V k t x =
      (√(1 + t) * ∏ i ∈ Finset.univ.erase j, cos (k i * π * x i)) * cos (k j * π * x j) := by
  have := congrFun (V_update k t x j) (x j)
  simpa using this

/-- **The second derivative along `x_j`**: `∂²V/∂x_j² = −(k_j π)² V`. -/
theorem deriv2_V (k : Fin d → ℕ) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    deriv (deriv fun y => V k t (Function.update x j y)) (x j) =
      -((k j : ℝ) * π) ^ 2 * V k t x := by
  rw [V_update, deriv2_cos_affine, V_eq k t x j]

/-- **Zero flux (Eq. (3))**: `∂V/∂x_j = 0` on the faces `x_j = 0` and `x_j = 1`. -/
theorem flux_zero (k : Fin d → ℕ) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) {y : ℝ}
    (hy : y = 0 ∨ y = 1) : deriv (fun y => V k t (Function.update x j y)) y = 0 := by
  rw [V_update, deriv_cos_affine]
  rcases hy with rfl | rfl
  · simp
  · simp [Real.sin_nat_mul_pi]

/-- The time derivative of `√(1 + t)`. -/
lemma hasDerivAt_sqrt_one_add {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun t => √(1 + t)) (1 / (2 * √(1 + t))) t := by
  have h := ((hasDerivAt_id t).const_add 1).sqrt (by simp; linarith)
  simpa using h

/-- `∂V/∂t = F / (2 √(1 + t))`. -/
lemma hasDerivAt_V (k : Fin d → ℕ) (x : Fin d → ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun t => V k t x) (F k x / (2 * √(1 + t))) t := by
  unfold V
  exact (hasDerivAt_sqrt_one_add ht).mul_const (F k x) |>.congr_deriv (by ring)

/-- **The monodomain equation (1) holds**: `χ (C_m ∂V/∂t + I_ion) − Σ (s_j / π²) ∂²V/∂x_j² = 0`
with `β = −Σ s_j k_j²`, for `t > −1` and `G(x) > 0`. -/
theorem monodomain (k : Fin d → ℕ) (s : Fin d → ℝ) (G : (Fin d → ℝ) → ℝ) (Cm χ : ℝ)
    (hχ : χ ≠ 0) {t : ℝ} (ht : -1 < t) (x : Fin d → ℝ) (hG : 0 < G x) :
    χ * (Cm * deriv (fun t => V k t x) t +
        iIon Cm χ (beta k s) (u₁ k G t x) (u₂ G t x) 0 (V k t x)) -
      ∑ j, s j / π ^ 2 * deriv (deriv fun y => V k t (Function.update x j y)) (x j) = 0 := by
  rw [(hasDerivAt_V k x ht).deriv]
  simp only [deriv2_V]
  have hsum : ∑ j, s j / π ^ 2 * (-((k j : ℝ) * π) ^ 2 * V k t x) = beta k s * V k t x := by
    rw [beta, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [hsum]
  have ha : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
  have hg : 0 < √(G x) := Real.sqrt_pos.2 hG
  have ha2 : 1 + t = √(1 + t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hg2 : G x = √(G x) ^ 2 := (Real.sq_sqrt hG.le).symm
  unfold iIon u₁ u₂ V
  rw [ha2, hg2]
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hg.le]
  field_simp
  ring

/-- **The cell equation for `u₁` (Eq. (2)) holds**: `∂u₁/∂t = f₁(u, V)`. -/
theorem hasDerivAt_u₁ (k : Fin d → ℕ) (G : (Fin d → ℝ) → ℝ) {t : ℝ} (ht : -1 < t)
    (x : Fin d → ℝ) (hG : 0 < G x) :
    HasDerivAt (fun t => u₁ k G t x) (f₁ (u₁ k G t x) (u₂ G t x) 0 (V k t x)) t := by
  have ha : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
  have hg : 0 < √(G x) := Real.sqrt_pos.2 hG
  have ha2 : 1 + t = √(1 + t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hg2 : G x = √(G x) ^ 2 := (Real.sq_sqrt hG.le).symm
  unfold u₁
  refine (((hasDerivAt_id' t).const_add 1).mul_const (G x)).add
    ((hasDerivAt_sqrt_one_add ht).mul_const (F k x)) |>.congr_deriv ?_
  simp only [f₁, u₂, V]
  rw [ha2, hg2, Real.sqrt_sq ha.le, Real.sqrt_sq hg.le]
  field_simp
  ring

/-- **The cell equation for `u₂` (Eq. (2)) holds**: `∂u₂/∂t = f₂(u, V)`. -/
theorem hasDerivAt_u₂ (k : Fin d → ℕ) (G : (Fin d → ℝ) → ℝ) {t : ℝ} (ht : -1 < t)
    (x : Fin d → ℝ) (hG : 0 < G x) :
    HasDerivAt (fun t => u₂ G t x) (f₂ (u₁ k G t x) (u₂ G t x) 0 (V k t x)) t := by
  have hg : 0 < √(G x) := Real.sqrt_pos.2 hG
  have h1 : (1 + t) * √(G x) ≠ 0 := mul_ne_zero (by linarith) hg.ne'
  have ha : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
  have ha2 : 1 + t = √(1 + t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hg2 : G x = √(G x) ^ 2 := (Real.sq_sqrt hG.le).symm
  have h := (((hasDerivAt_id' t).const_add 1).mul_const (√(G x))).inv h1
  unfold u₂
  simp only [one_div]
  refine h.congr_deriv ?_
  simp only [f₂, u₁, V]
  rw [ha2, hg2, Real.sqrt_sq ha.le, Real.sqrt_sq hg.le]
  field_simp
  ring

/-- **The initial conditions** of the FDA problems: `V(0) = F`, `u₁(0) = G + F`,
`u₂(0) = G^(−1/2)`. -/
theorem initial (k : Fin d → ℕ) (G : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    V k 0 x = F k x ∧ u₁ k G 0 x = G x + F k x ∧ u₂ G 0 x = 1 / √(G x) := by
  simp [V, u₁, u₂]

/-- The exact extracellular potential of the bidomain problems: `φ_e = −κ V + C(t)`, with `C`
any function of time (FDA 2023, Section 3.2). -/
def φe (k : Fin d → ℕ) (κ : ℝ) (C : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ := -κ * V k t x + C t

lemma φe_update (k : Fin d → ℕ) (κ : ℝ) (C : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    (fun y => φe k κ C t (Function.update x j y)) = fun y =>
      (-κ * (√(1 + t) * ∏ i ∈ Finset.univ.erase j, cos (k i * π * x i))) * cos (k j * π * y) +
        C t := by
  funext y
  rw [φe, congrFun (V_update k t x j) y]
  ring

lemma deriv2_φe (k : Fin d → ℕ) (κ : ℝ) (C : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    deriv (deriv fun y => φe k κ C t (Function.update x j y)) (x j) =
      -κ * (-((k j : ℝ) * π) ^ 2 * V k t x) := by
  rw [φe_update, deriv2_cos_affine, V_eq k t x j]
  ring

lemma deriv2_V_add_φe (k : Fin d → ℕ) (κ : ℝ) (C : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    deriv (deriv fun y => V k t (Function.update x j y) + φe k κ C t (Function.update x j y))
      (x j) = (1 - κ) * (-((k j : ℝ) * π) ^ 2 * V k t x) := by
  have : (fun y => V k t (Function.update x j y) + φe k κ C t (Function.update x j y)) =
      fun y => ((1 - κ) * (√(1 + t) * ∏ i ∈ Finset.univ.erase j, cos (k i * π * x i))) *
        cos (k j * π * y) + C t := by
    funext y
    rw [congrFun (V_update k t x j) y, congrFun (φe_update k κ C t x j) y]
    ring
  rw [this, deriv2_cos_affine, V_eq k t x j]
  ring

/-- **The bidomain equation (4) holds**: with `σ_i = diag(s_j) / π²` and `β = (1 − κ) beta`,
`χ (C_m ∂V/∂t + I_ion) − Σ σ_i,j ∂²(V + φ_e)/∂x_j² = 0`. -/
theorem bidomain_voltage (k : Fin d → ℕ) (s : Fin d → ℝ) (G : (Fin d → ℝ) → ℝ) (Cm χ κ : ℝ)
    (C : ℝ → ℝ) (hχ : χ ≠ 0) {t : ℝ} (ht : -1 < t) (x : Fin d → ℝ) (hG : 0 < G x) :
    χ * (Cm * deriv (fun t => V k t x) t +
        iIon Cm χ ((1 - κ) * beta k s) (u₁ k G t x) (u₂ G t x) 0 (V k t x)) -
      ∑ j, s j / π ^ 2 * deriv (deriv fun y =>
        V k t (Function.update x j y) + φe k κ C t (Function.update x j y)) (x j) = 0 := by
  rw [(hasDerivAt_V k x ht).deriv]
  simp only [deriv2_V_add_φe]
  have hsum : ∑ j, s j / π ^ 2 * ((1 - κ) * (-((k j : ℝ) * π) ^ 2 * V k t x)) =
      (1 - κ) * beta k s * V k t x := by
    rw [beta, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [hsum]
  have ha : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
  have hg : 0 < √(G x) := Real.sqrt_pos.2 hG
  have ha2 : 1 + t = √(1 + t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hg2 : G x = √(G x) ^ 2 := (Real.sq_sqrt hG.le).symm
  unfold iIon u₁ u₂ V
  rw [ha2, hg2, Real.sqrt_sq ha.le, Real.sqrt_sq hg.le]
  field_simp
  ring

/-- **The bidomain equation (5) holds**: with `σ_e = (1 − κ) σ_i / κ` (`κ ≠ 0`),
`Σ ((σ_i + σ_e) ∂²φ_e/∂x_j² + σ_i ∂²V/∂x_j²) = 0`. -/
theorem bidomain_extracellular (k : Fin d → ℕ) (s : Fin d → ℝ) (κ : ℝ) (hκ : κ ≠ 0)
    (C : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    ∑ j, ((s j / π ^ 2 + (1 - κ) / κ * (s j / π ^ 2)) *
        deriv (deriv fun y => φe k κ C t (Function.update x j y)) (x j) +
      s j / π ^ 2 * deriv (deriv fun y => V k t (Function.update x j y)) (x j)) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [deriv2_φe, deriv2_V]
  field_simp
  ring

/-! ### Bidomain with bath (FDA 2023, Section 3.3)

Along `x₁`: tissue on `[0, 1]`, bath on `[−1, 0]` and `[1, 2]`. With `σ_i = s / π²` along `x₁`,
`σ_e = (1 − κ) σ_i / κ`, a bath conductivity `σ_b` and a stimulus `α` at the bath edges, put
`a = α / σ_e` and `b = α / σ_b`. The exact solution is `V = √(1 + t) cos(π x) − a x`,
`u₃ = −a x`, `u₁`, `u₂` as before, and `φ_e = −κ √(1 + t) cos(π x) + a x + C` in the tissue,
`−κ √(1 + t) + b x + C` on the left bath and `κ √(1 + t) + a + b (x − 1) + C` on the right one.
The FDA problems take `s = 1.1`, `κ = 1/√2`, `α = 0.01`, `σ_b = σ_e / 2` and
`β = −1.1 (1 − κ)`. -/

namespace Bath

/-- The exact voltage in the tissue: `√(1 + t) cos(π x) − a x`. -/
def V (a t x : ℝ) : ℝ := √(1 + t) * cos (π * x) - a * x

/-- The exact `u₃ = −a x` (constant in time). -/
def u₃ (a x : ℝ) : ℝ := -a * x

/-- The exact `u₁ = (1 + t) G + √(1 + t) cos(π x)`, with `G` the value of `G` at the point. -/
def u₁ (g t x : ℝ) : ℝ := (1 + t) * g + √(1 + t) * cos (π * x)

/-- The exact `u₂ = 1 / ((1 + t) √G)`. -/
def u₂ (g t : ℝ) : ℝ := 1 / ((1 + t) * √g)

/-- The exact extracellular potential in the tissue: `−κ √(1 + t) cos(π x) + a x + C`. -/
def φT (κ a c t x : ℝ) : ℝ := -κ * √(1 + t) * cos (π * x) + a * x + c

/-- The exact extracellular potential in the left bath: `−κ √(1 + t) + b x + C`. -/
def φL (κ b c t x : ℝ) : ℝ := -κ * √(1 + t) + b * x + c

/-- The exact extracellular potential in the right bath: `κ √(1 + t) + a + b (x − 1) + C`. -/
def φR (κ a b c t x : ℝ) : ℝ := κ * √(1 + t) + a + b * (x - 1) + c

lemma hasDerivAt_V (a x : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun t => V a t x) (cos (π * x) / (2 * √(1 + t))) t := by
  unfold V
  exact ((hasDerivAt_sqrt_one_add ht).mul_const (cos (π * x))).sub_const (a * x)
    |>.congr_deriv (by ring)

lemma hasDerivAt_x_V (a t x : ℝ) :
    HasDerivAt (fun x => V a t x) (-(√(1 + t) * π * sin (π * x)) - a) x := by
  unfold V
  have h := (((hasDerivAt_id' x).const_mul π).cos.const_mul (√(1 + t))).sub
    ((hasDerivAt_id' x).const_mul a)
  exact h.congr_deriv (by ring)

lemma deriv_x_V (a t : ℝ) : deriv (fun x => V a t x) = fun x => -(√(1 + t) * π * sin (π * x)) - a :=
  funext fun x => (hasDerivAt_x_V a t x).deriv

lemma deriv2_x_V (a t x : ℝ) :
    deriv (deriv fun x => V a t x) x = -π ^ 2 * (√(1 + t) * cos (π * x)) := by
  rw [deriv_x_V]
  have h := ((((hasDerivAt_id' x).const_mul π).sin.const_mul (√(1 + t) * π)).neg).sub_const a
  exact h.congr_deriv (by ring) |>.deriv

lemma hasDerivAt_x_φT (κ a c t x : ℝ) :
    HasDerivAt (fun x => φT κ a c t x) (κ * √(1 + t) * π * sin (π * x) + a) x := by
  unfold φT
  have h := ((((hasDerivAt_id' x).const_mul π).cos.const_mul (-κ * √(1 + t))).add
    ((hasDerivAt_id' x).const_mul a)).add_const c
  exact h.congr_deriv (by ring)

lemma deriv_x_φT (κ a c t : ℝ) :
    deriv (fun x => φT κ a c t x) = fun x => κ * √(1 + t) * π * sin (π * x) + a :=
  funext fun x => (hasDerivAt_x_φT κ a c t x).deriv

lemma deriv2_x_φT (κ a c t x : ℝ) :
    deriv (deriv fun x => φT κ a c t x) x = κ * π ^ 2 * (√(1 + t) * cos (π * x)) := by
  rw [deriv_x_φT]
  have h := (((hasDerivAt_id' x).const_mul π).sin.const_mul (κ * √(1 + t) * π)).add_const a
  exact h.congr_deriv (by ring) |>.deriv

lemma deriv2_x_V_add_φT (κ a c t x : ℝ) :
    deriv (deriv fun x => V a t x + φT κ a c t x) x =
      -(1 - κ) * π ^ 2 * (√(1 + t) * cos (π * x)) := by
  have : (fun x => V a t x + φT κ a c t x) = fun x => (1 - κ) * √(1 + t) * cos (π * x) + c := by
    funext x; unfold V φT; ring
  rw [this]
  have e : (fun x => (1 - κ) * √(1 + t) * cos (π * x) + c) =
      fun x => ((1 - κ) * √(1 + t)) * cos (π * x) + c := rfl
  rw [e, deriv_cos_affine]
  have h := ((((hasDerivAt_id' x).const_mul π).sin.const_mul ((1 - κ) * √(1 + t) * π)).neg)
  exact h.congr_deriv (by ring) |>.deriv

/-- **Eq. (4) holds in the tissue**: with `σ_i = s / π²` and `β = −s (1 − κ)`,
`χ (C_m ∂V/∂t + I_ion(u, V)) − σ_i ∂²(V + φ_e)/∂x² = 0`. -/
theorem voltage (s κ a c g Cm χ : ℝ) (hχ : χ ≠ 0) {t : ℝ} (ht : -1 < t) (x : ℝ) (hg : 0 < g) :
    χ * (Cm * deriv (fun t => V a t x) t +
        iIon Cm χ (-(s * (1 - κ))) (u₁ g t x) (u₂ g t) (u₃ a x) (V a t x)) -
      s / π ^ 2 * deriv (deriv fun x => V a t x + φT κ a c t x) x = 0 := by
  rw [(hasDerivAt_V a x ht).deriv, deriv2_x_V_add_φT]
  have ha : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
  have hgs : 0 < √g := Real.sqrt_pos.2 hg
  have ha2 : 1 + t = √(1 + t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hg2 : g = √g ^ 2 := (Real.sq_sqrt hg.le).symm
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold iIon u₁ u₂ u₃ V
  rw [ha2, hg2, Real.sqrt_sq ha.le, Real.sqrt_sq hgs.le]
  field_simp
  ring

/-- **Eq. (5) holds in the tissue**: with `σ_e = (1 − κ) σ_i / κ` (`κ ≠ 0`),
`(σ_i + σ_e) ∂²φ_e/∂x² + σ_i ∂²V/∂x² = 0`. -/
theorem extracellular (s κ a c t x : ℝ) (hκ : κ ≠ 0) :
    (s / π ^ 2 + (1 - κ) / κ * (s / π ^ 2)) * deriv (deriv fun x => φT κ a c t x) x +
      s / π ^ 2 * deriv (deriv fun x => V a t x) x = 0 := by
  rw [deriv2_x_φT, deriv2_x_V]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **The cell equation for `u₁` (Eq. (6)) holds**, with `u₃ = −a x`. -/
theorem hasDerivAt_u₁ (a g : ℝ) {t : ℝ} (ht : -1 < t) (x : ℝ) (hg : 0 < g) :
    HasDerivAt (fun t => u₁ g t x) (f₁ (u₁ g t x) (u₂ g t) (u₃ a x) (V a t x)) t := by
  have ha : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
  have hgs : 0 < √g := Real.sqrt_pos.2 hg
  have ha2 : 1 + t = √(1 + t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hg2 : g = √g ^ 2 := (Real.sq_sqrt hg.le).symm
  unfold u₁
  refine (((hasDerivAt_id' t).const_add 1).mul_const g).add
    ((hasDerivAt_sqrt_one_add ht).mul_const (cos (π * x))) |>.congr_deriv ?_
  simp only [f₁, u₂, u₃, V]
  rw [ha2, hg2, Real.sqrt_sq ha.le, Real.sqrt_sq hgs.le]
  field_simp
  ring

/-- **The cell equation for `u₂` (Eq. (6)) holds**, with `u₃ = −a x`. (`u₃` is constant in
time, and its rate is `0`.) -/
theorem hasDerivAt_u₂ (a g : ℝ) {t : ℝ} (ht : -1 < t) (x : ℝ) (hg : 0 < g) :
    HasDerivAt (fun t => u₂ g t) (f₂ (u₁ g t x) (u₂ g t) (u₃ a x) (V a t x)) t := by
  have hgs : 0 < √g := Real.sqrt_pos.2 hg
  have h1 : (1 + t) * √g ≠ 0 := mul_ne_zero (by linarith) hgs.ne'
  have ha : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
  have ha2 : 1 + t = √(1 + t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hg2 : g = √g ^ 2 := (Real.sq_sqrt hg.le).symm
  have h := (((hasDerivAt_id' t).const_add 1).mul_const (√g)).inv h1
  unfold u₂
  simp only [one_div]
  refine h.congr_deriv ?_
  simp only [f₂, u₁, u₃, V]
  rw [ha2, hg2, Real.sqrt_sq ha.le, Real.sqrt_sq hgs.le]
  field_simp
  ring

lemma deriv_x_φL (κ b c t : ℝ) : deriv (fun x => φL κ b c t x) = fun _ => b :=
  funext fun x => (((hasDerivAt_id' x).const_mul b).const_add (-κ * √(1 + t))).add_const c
    |>.congr_deriv (by ring) |>.deriv

lemma deriv_x_φR (κ a b c t : ℝ) : deriv (fun x => φR κ a b c t x) = fun _ => b := by
  funext x
  have h := ((((hasDerivAt_id' x).sub_const 1).const_mul b).const_add
    (κ * √(1 + t) + a)).add_const c
  exact h.congr_deriv (by ring) |>.deriv

/-- **Eq. (9) holds in the left bath**: `σ_b ∂²φ_e/∂x² = 0`. -/
theorem bath_left (σb κ b c t x : ℝ) : σb * deriv (deriv fun x => φL κ b c t x) x = 0 := by
  rw [deriv_x_φL]; simp

/-- **Eq. (9) holds in the right bath.** -/
theorem bath_right (σb κ a b c t x : ℝ) : σb * deriv (deriv fun x => φR κ a b c t x) x = 0 := by
  rw [deriv_x_φR]; simp

/-- **`φ_e` is continuous across the left interface** `x = 0`. -/
theorem continuous_left (κ a b c t : ℝ) : φL κ b c t 0 = φT κ a c t 0 := by
  simp [φL, φT]

/-- **`φ_e` is continuous across the right interface** `x = 1`. -/
theorem continuous_right (κ a b c t : ℝ) : φT κ a c t 1 = φR κ a b c t 1 := by
  simp [φT, φR]

/-- **The extracellular current is continuous across the left interface**:
`σ_e ∂φ_e/∂x` from the tissue equals `σ_b ∂φ_e/∂x` from the bath, when `a = α / σ_e` and
`b = α / σ_b`. -/
theorem current_left (κ c t α σe σb : ℝ) (he : σe ≠ 0) (hb : σb ≠ 0) :
    σe * deriv (fun x => φT κ (α / σe) c t x) 0 =
      σb * deriv (fun x => φL κ (α / σb) c t x) 0 := by
  rw [deriv_x_φT, deriv_x_φL]
  simp only [mul_zero, Real.sin_zero, zero_add]
  field_simp

/-- **The extracellular current is continuous across the right interface.** -/
theorem current_right (κ c t α σe σb : ℝ) (he : σe ≠ 0) (hb : σb ≠ 0) :
    σe * deriv (fun x => φT κ (α / σe) c t x) 1 =
      σb * deriv (fun x => φR κ (α / σe) (α / σb) c t x) 1 := by
  rw [deriv_x_φT, deriv_x_φR]
  simp only [mul_one, Real.sin_pi, mul_zero, zero_add]
  field_simp

/-- **No intracellular current crosses the tissue's faces (Eq. (7))**: `∂(V + φ_e)/∂x = 0` at
`x = 0` and `x = 1`. -/
theorem flux_intra (κ a c t : ℝ) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    deriv (fun x => V a t x + φT κ a c t x) x = 0 := by
  have h := (hasDerivAt_x_V a t x).add (hasDerivAt_x_φT κ a c t x)
  rw [show (fun x => V a t x + φT κ a c t x) = (fun x => V a t x) + fun x => φT κ a c t x
    from rfl, h.deriv]
  rcases hx with rfl | rfl
  · simp
  · simp [Real.sin_pi]

/-- **The stimulus at the left edge (Eq. (10))**: with the outward normal `−1`,
`n σ_b ∂φ_e/∂x = −α` at `x = −1`. -/
theorem edge_left (κ c t α σb : ℝ) (hb : σb ≠ 0) :
    -(σb * deriv (fun x => φL κ (α / σb) c t x) (-1)) = -α := by
  rw [deriv_x_φL]; field_simp

/-- **The stimulus at the right edge (Eq. (10))**: `σ_b ∂φ_e/∂x = α` at `x = 2`. -/
theorem edge_right (κ a c t α σb : ℝ) (hb : σb ≠ 0) :
    σb * deriv (fun x => φR κ a (α / σb) c t x) 2 = α := by
  rw [deriv_x_φR]; field_simp

/-- **The initial conditions** of the FDA bath problems: `V(0) = cos(π x) − a x`,
`u₁(0) = G + cos(π x)`, `u₂(0) = G^(−1/2)`. -/
theorem initial (a g x : ℝ) :
    V a 0 x = cos (π * x) - a * x ∧ u₁ g 0 x = g + cos (π * x) ∧ u₂ g 0 = 1 / √g := by
  simp [V, u₁, u₂]

/-- **The ground electrode variant**: with `C = κ √(1 + t) + b`, `φ_e = 0` at `x = −1`. -/
theorem ground (κ b t : ℝ) : φL κ b (κ * √(1 + t) + b) t (-1) = 0 := by
  simp [φL]; ring

end Bath

end CardiacTestProblems

end Englib
