/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Sector.Continuous.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Englib.Control.Sector
public import Englib.Core.QuadForm.Deriv

/-!
# Sector nonlinearities in continuous time: the circle criterion

The continuous-time version of `Englib.Control.Sector`. The Lur'e system is
`ẋ = A x + B φ(t)`, `y = C x`, where each channel `φᵢ(t)` stays in its sector
`(φᵢ − aᵢ yᵢ)(φᵢ − bᵢ yᵢ) ≤ 0` at every time `t`.

A **continuous sector certificate** gives `P`, `ε > 0`, a rate `α > 0` and multipliers
`τᵢ ≥ 0` with `P − ε I ≽ 0` and
`M = [[−(AᵀP + PA) − 2αP + Cᵀ T_ab C, −PB − Cᵀ T_s / 2], [·, T]] ≽ 0`,
where `T = diag(τ)`, `T_ab = diag(τᵢ aᵢ bᵢ)` and `T_s = diag(τᵢ (aᵢ + bᵢ))`. Then
`V(x) = xᵀ P x` satisfies `V̇ ≤ −2α V` **for every nonlinearity in the sector**, even one that
changes with time, so every state goes to `0` at least as fast as `e^{−αt}`. This is the
S-procedure form of the circle criterion.

## Main definitions

* `Lure.ctSectorMatrix`: the matrix `M` above.
* `Lure.CTSectorCert`, `Lure.CTSectorCert.Valid` (decidable over `ℚ`).

## Main statements

* `Lure.quadForm_ctSectorMatrix`:
  `(x, φ)ᵀ M (x, φ) = −V̇ − 2α V(x) + Σᵢ τᵢ (φᵢ − aᵢyᵢ)(φᵢ − bᵢyᵢ)`, with
  `V̇ = (A x + B φ)ᵀ P x + xᵀ P (A x + B φ)`.
* `Lure.CTSectorCert.Valid.deriv_le`: `V̇ ≤ −2α V` when every `φᵢ` is in its sector.
* `Lure.CTSectorCert.Valid.map_rat`: a certificate checked over `ℚ` is valid over `ℝ`.
* Over `ℝ`, along every motion whose nonlinearities stay in their sectors:
  `Valid.decay` (`V(x(t)) ≤ e^{−2αt} V(x(0))`), `Valid.sq_le`
  (`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε`), `Valid.sq_le_inv` (`x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} V(x(0))`)
  and `Valid.tendsto_zero`.

## Implementation notes

A motion is any `x : ℝ → σ → ℝ` with derivative `A x(t) + B φ(t)` at every `t`, where `φ`
is any function of time whose values stay in the sectors: nothing else is assumed about the
nonlinearity (no continuity, no memorylessness). The sector condition is required at every
time, not only for `t ≥ 0`; a motion that starts at `t = 0` can be extended backwards by any
solution of the same system. A sector that holds only near `y = 0` gives nothing here. The
condition is sufficient, not necessary.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

Lur'e system, absolute stability, circle criterion, sector nonlinearity, saturation,
continuous time, S-procedure, Lyapunov

## Summary

- Contents: the same in continuous time, `ẋ = A x + B φ(t)`
- Results: `V̇ ≤ −2αV` **for every nonlinearity in the sector**, decay, per-state bounds,
  convergence (circle criterion)

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset Filter Topology

namespace Englib

namespace Lure

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The continuous-time sector matrix of `G` for `P`, `α`, the multipliers `τ` and the
sectors `[a, b]` (see the module docstring). -/
def ctSectorMatrix (G : Lure K σ ι) (P : Matrix σ σ K) (alpha : K) (tau a b : ι → K) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) K :=
  fromBlocks (-(G.Aᵀ * P + P * G.A) - (2 * alpha) • P +
      G.Cᵀ * diagonal (fun i => tau i * a i * b i) * G.C)
    (-(P * G.B) - (1 / 2 : K) • (G.Cᵀ * diagonal (fun i => tau i * (a i + b i))))
    (-(G.Bᵀ * P) - (1 / 2 : K) • (diagonal (fun i => tau i * (a i + b i)) * G.C))
    (diagonal tau)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `v ⬝ (diag d · w) = Σᵢ dᵢ vᵢ wᵢ`. -/
private lemma dot_diag' (d v w : ι → K) :
    v ⬝ᵥ (diagonal d *ᵥ w) = ∑ i, d i * v i * w i := by
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq σ] in
/-- The quadratic form of the continuous sector matrix:
`(x, φ)ᵀ M (x, φ) = −V̇ − 2α V(x) + Σᵢ τᵢ (φᵢ − aᵢ yᵢ)(φᵢ − bᵢ yᵢ)`, with `y = C x` and
`V̇ = (A x + B φ)ᵀ P x + xᵀ P (A x + B φ)`. -/
theorem quadForm_ctSectorMatrix (G : Lure K σ ι) (P : Matrix σ σ K) (alpha : K)
    (tau a b : ι → K) (x : σ → K) (φ : ι → K) :
    quadForm (ctSectorMatrix G P alpha tau a b) (Sum.elim x φ) =
      -(G.step x φ ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ G.step x φ)) - 2 * alpha * quadForm P x +
        ∑ i, tau i * ((φ i - a i * (G.C *ᵥ x) i) * (φ i - b i * (G.C *ᵥ x) i)) := by
  simp only [quadForm, ctSectorMatrix, step, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    sub_mulVec, add_mulVec, neg_mulVec, smul_mulVec, ← mulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, add_dotProduct,
    mulVec_add, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose, dot_diag']
  have e1 : ∑ i, tau i * ((φ i - a i * (G.C *ᵥ x) i) * (φ i - b i * (G.C *ᵥ x) i)) =
      ∑ i, tau i * a i * b i * (G.C *ᵥ x) i * (G.C *ᵥ x) i -
        ∑ i, tau i * (a i + b i) * (G.C *ᵥ x) i * φ i + ∑ i, tau i * φ i * φ i := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, tau i * (a i + b i) * φ i * (G.C *ᵥ x) i =
      ∑ i, tau i * (a i + b i) * (G.C *ᵥ x) i * φ i := sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  ring

end Field

/-- The Lur'e system cast from `ℚ` to `ℝ`. -/
def castRat (G : Lure ℚ σ ι) : Lure ℝ σ ι :=
  ⟨G.A.map Rat.cast, G.B.map Rat.cast, G.C.map Rat.cast⟩

/-- A continuous-time sector certificate: `P`, `ε`, `α`, the multipliers `τ`, the sectors and
`LDLᵀ` factorisations of `P − ε I` and of the continuous sector matrix. -/
structure CTSectorCert (σ ι K : Type) where
  /-- The Lyapunov matrix. -/
  P : Matrix σ σ K
  /-- Lower bound: `P ≽ ε I`. -/
  eps : K
  /-- The decay rate: `V̇ ≤ −2α V`. -/
  alpha : K
  /-- The multipliers `τᵢ ≥ 0`, one per channel. -/
  tau : ι → K
  /-- Lower slopes `aᵢ` of the sectors. -/
  a : ι → K
  /-- Upper slopes `bᵢ` of the sectors. -/
  b : ι → K
  /-- Factor of `P − ε I`. -/
  L₁ : Matrix σ σ K
  /-- Diagonal for `P − ε I`. -/
  D₁ : σ → K
  /-- Factor of the continuous sector matrix. -/
  L₂ : Matrix (σ ⊕ ι) (σ ⊕ ι) K
  /-- Diagonal for the continuous sector matrix. -/
  D₂ : σ ⊕ ι → K

namespace CTSectorCert

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Validity of a continuous sector certificate for `G`. -/
def Valid (G : Lure K σ ι) (c : CTSectorCert σ ι K) : Prop :=
  0 < c.eps ∧ 0 < c.alpha ∧ (∀ i, 0 ≤ c.tau i) ∧
    PSDCert (c.P - c.eps • 1) c.L₁ c.D₁ ∧
    PSDCert (ctSectorMatrix G c.P c.alpha c.tau c.a c.b) c.L₂ c.D₂

instance (G : Lure K σ ι) (c : CTSectorCert σ ι K) : Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

variable {G : Lure K σ ι} {c : CTSectorCert σ ι K}

/-- `ε |x|² ≤ V(x)`. -/
theorem Valid.lower (h : c.Valid G) (x : σ → K) : c.eps * (x ⬝ᵥ x) ≤ quadForm c.P x := by
  have := h.2.2.2.1.nonneg x
  rw [quadForm_sub, quadForm_smul, quadForm_one] at this
  linarith

/-- `0 ≤ V(x)`. -/
theorem Valid.quadForm_nonneg (h : c.Valid G) (x : σ → K) : 0 ≤ quadForm c.P x :=
  le_trans (mul_nonneg h.1.le (sum_nonneg fun i _ => mul_self_nonneg (x i))) (h.lower x)

omit [IsStrictOrderedRing K] in
/-- `P` is symmetric (from the factorisation of `P − ε I`). -/
theorem Valid.symm (h : c.Valid G) : c.Pᵀ = c.P := by
  have e := PSDCert.transpose_eq h.2.2.2.1
  rw [transpose_sub, transpose_smul, transpose_one] at e
  exact sub_left_inj.mp e

/-- **Decay for every nonlinearity in the sector**: if each `φᵢ` is in `[aᵢ, bᵢ]` at
`yᵢ = (C x)ᵢ`, then `V̇ = (A x + B φ)ᵀ P x + xᵀ P (A x + B φ) ≤ −2α V(x)`. -/
theorem Valid.deriv_le (h : c.Valid G) (x : σ → K) {φ : ι → K}
    (hφ : ∀ i, InSector (c.a i) (c.b i) ((G.C *ᵥ x) i) (φ i)) :
    G.step x φ ⬝ᵥ (c.P *ᵥ x) + x ⬝ᵥ (c.P *ᵥ G.step x φ) ≤ -(2 * c.alpha) * quadForm c.P x := by
  have hM := h.2.2.2.2.nonneg (Sum.elim x φ)
  rw [quadForm_ctSectorMatrix] at hM
  have hs : ∑ i, c.tau i * ((φ i - c.a i * (G.C *ᵥ x) i) * (φ i - c.b i * (G.C *ᵥ x) i)) ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h.2.2.1 i) (hφ i)
  linarith

end Field

/-- The certificate cast from `ℚ` to `ℝ`. -/
def castRat (c : CTSectorCert σ ι ℚ) : CTSectorCert σ ι ℝ :=
  ⟨c.P.map Rat.cast, c.eps, c.alpha, fun i => (c.tau i : ℝ), fun i => (c.a i : ℝ),
    fun i => (c.b i : ℝ), c.L₁.map Rat.cast, fun i => (c.D₁ i : ℝ), c.L₂.map Rat.cast,
    fun i => (c.D₂ i : ℝ)⟩

/-- A certificate checked over `ℚ` is valid over `ℝ` after casting. -/
theorem Valid.map_rat {G : Lure ℚ σ ι} {c : CTSectorCert σ ι ℚ} (h : c.Valid G) :
    c.castRat.Valid G.castRat := by
  obtain ⟨he, ha, ht, h1, h2⟩ := h
  refine ⟨by simp only [castRat]; exact_mod_cast he, by simp only [castRat]; exact_mod_cast ha,
    fun i => by simp only [castRat]; exact_mod_cast ht i, ?_, ?_⟩
  · have := h1.map_rat (K := ℝ)
    convert this using 1
    · ext i j
      simp [castRat, Matrix.sub_apply, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    · rfl
    · rfl
  · have := h2.map_rat (K := ℝ)
    convert this using 1
    · ext (i | i) (j | j) <;>
        simp [ctSectorMatrix, castRat, Lure.castRat, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.diagonal_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    · rfl
    · rfl

section Real

variable {G : Lure ℝ σ ι} {c : CTSectorCert σ ι ℝ}

/-- **Exponential decay for every nonlinearity in the sector**: if `ẋ(t) = A x(t) + B φ(t)`
at every `t`, with every `φ(t)ᵢ` in its sector at `(C x(t))ᵢ` (the nonlinearity may change
with time), then `V(x(t)) ≤ e^{−2αt} V(x(0))` for `t ≥ 0`. -/
theorem Valid.decay (h : c.Valid G) {x : ℝ → σ → ℝ} {φ : ℝ → ι → ℝ}
    (hx : ∀ t, HasDerivAt x (G.step (x t) (φ t)) t)
    (hφ : ∀ t i, InSector (c.a i) (c.b i) ((G.C *ᵥ x t) i) (φ t i)) {t : ℝ} (ht : 0 ≤ t) :
    quadForm c.P (x t) ≤ Real.exp (-(2 * c.alpha) * t) * quadForm c.P (x 0) := by
  set g := fun r => Real.exp (r * (2 * c.alpha)) * quadForm c.P (x r)
  have hg : ∀ r, HasDerivAt g (Real.exp (r * (2 * c.alpha)) * (2 * c.alpha) *
      quadForm c.P (x r) + Real.exp (r * (2 * c.alpha)) *
        (G.step (x r) (φ r) ⬝ᵥ (c.P *ᵥ x r) + x r ⬝ᵥ (c.P *ᵥ G.step (x r) (φ r)))) r :=
    fun r => ((hasDerivAt_mul_const (2 * c.alpha)).exp).mul (hasDerivAt_quadForm c.P (hx r))
  have hanti : Antitone g :=
    antitone_of_hasDerivAt_nonpos hg fun r => by
      have hd := h.deriv_le (x r) (hφ r)
      have he := Real.exp_pos (r * (2 * c.alpha))
      simp only [Pi.zero_apply]
      nlinarith [mul_le_mul_of_nonneg_left hd he.le]
  have := hanti ht
  simp only [g, zero_mul, Real.exp_zero, one_mul] at this
  rw [show -(2 * c.alpha) * t = -(t * (2 * c.alpha)) by ring, Real.exp_neg,
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact this

/-- **Transient bound**: under the same conditions, `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for
`t ≥ 0`. -/
theorem Valid.sq_le (h : c.Valid G) {x : ℝ → σ → ℝ} {φ : ℝ → ι → ℝ}
    (hx : ∀ t, HasDerivAt x (G.step (x t) (φ t)) t)
    (hφ : ∀ t i, InSector (c.a i) (c.b i) ((G.C *ᵥ x t) i) (φ t i)) {t : ℝ} (ht : 0 ≤ t)
    (i : σ) : x t i ^ 2 ≤ Real.exp (-(2 * c.alpha) * t) * quadForm c.P (x 0) / c.eps := by
  have hi : x t i ^ 2 ≤ x t ⬝ᵥ x t := by
    rw [sq]
    exact single_le_sum (f := fun j => x t j * x t j) (fun j _ => mul_self_nonneg _)
      (mem_univ i)
  rw [le_div_iff₀ h.1]
  calc x t i ^ 2 * c.eps ≤ (x t ⬝ᵥ x t) * c.eps := mul_le_mul_of_nonneg_right hi h.1.le
    _ = c.eps * (x t ⬝ᵥ x t) := mul_comm _ _
    _ ≤ quadForm c.P (x t) := h.lower _
    _ ≤ _ := h.decay hx hφ ht

/-- **Per-state bound**: with `G⁻¹` given as `Pinv` (`P · Pinv = 1`),
`x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} V(x(0))` for `t ≥ 0`, never worse than `sq_le`. -/
theorem Valid.sq_le_inv (h : c.Valid G) {Pinv : Matrix σ σ ℝ} (hG : c.P * Pinv = 1)
    {x : ℝ → σ → ℝ} {φ : ℝ → ι → ℝ} (hx : ∀ t, HasDerivAt x (G.step (x t) (φ t)) t)
    (hφ : ∀ t i, InSector (c.a i) (c.b i) ((G.C *ᵥ x t) i) (φ t i)) {t : ℝ} (ht : 0 ≤ t)
    (i : σ) : x t i ^ 2 ≤ Pinv i i * (Real.exp (-(2 * c.alpha) * t) * quadForm c.P (x 0)) :=
  (sq_le_inv_mul_quadForm h.symm h.quadForm_nonneg hG _ i).trans
    (mul_le_mul_of_nonneg_left (h.decay hx hφ ht) (inv_diag_nonneg h.quadForm_nonneg hG i))

/-- **Convergence**: every motion whose nonlinearities stay in their sectors goes to `0`. -/
theorem Valid.tendsto_zero (h : c.Valid G) {x : ℝ → σ → ℝ} {φ : ℝ → ι → ℝ}
    (hx : ∀ t, HasDerivAt x (G.step (x t) (φ t)) t)
    (hφ : ∀ t i, InSector (c.a i) (c.b i) ((G.C *ᵥ x t) i) (φ t i)) (i : σ) :
    Tendsto (fun t => x t i) atTop (𝓝 0) := by
  set C := quadForm c.P (x 0) / c.eps
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * c.alpha) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith [h.2.1]))
  have hC : Tendsto (fun t : ℝ => Real.exp (-(2 * c.alpha) * t) * C) atTop (𝓝 0) := by
    simpa using hexp.mul_const C
  have hsq : Tendsto (fun t => x t i ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
      (Eventually.of_forall fun t => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := h.sq_le hx hφ ht i
    simp only [C]
    linarith [this, show Real.exp (-(2 * c.alpha) * t) * quadForm c.P (x 0) / c.eps =
      Real.exp (-(2 * c.alpha) * t) * (quadForm c.P (x 0) / c.eps) by ring]
  have habs : Tendsto (fun t => |x t i|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs

end Real

end CTSectorCert

end Lure

namespace LureQ

variable {n m : ℕ}

/-- The checker's `ctSectorMatrix` (over `ℚ`, in `Defs`, written by hand) is
`Lure.ctSectorMatrix`. -/
theorem ctSectorMatrix_eq (G : LureQ n m) (P : Fin n → Fin n → ℚ) (alpha : ℚ)
    (tau a b : Fin m → ℚ) :
    G.ctSectorMatrix P alpha tau a b =
      MatQ.ofMat (Lure.ctSectorMatrix G.toLure P alpha tau a b) := by
  simp only [LureQ.ctSectorMatrix, MatQ.mul_eq, MatQ.transpose_eq, MatQ.diagonal_eq,
    MatQ.add_eq, MatQ.sub_eq, MatQ.smul_eq, MatQ.neg_eq, MatQ.fromBlocks_eq]
  rfl

end LureQ

namespace CTSectorCertQ

variable {n m : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : CTSectorCertQ n m) : Lure.CTSectorCert (Fin n) (Fin m) ℚ :=
  { P := c.P, eps := c.eps, alpha := c.alpha, tau := c.tau, a := c.a, b := c.b, L₁ := c.L₁,
    D₁ := c.D₁, L₂ := c.L₂, D₂ := c.D₂ }

/-- The checker's `CTSectorCertQ.Valid` (over `ℚ`, in `Defs`, written by hand) is
`Lure.CTSectorCert.Valid`. -/
theorem valid_iff {G : LureQ n m} {c : CTSectorCertQ n m} :
    c.Valid G ↔ c.toCert.Valid G.toLure := by
  simp only [CTSectorCertQ.Valid, Lure.CTSectorCert.Valid, toCert, LureQ.ctSectorMatrix_eq,
    MatQ.sub_eq, MatQ.smul_eq, MatQ.one_eq, MatQ.psdCert_iff, MatQ.nonneg_iff]

end CTSectorCertQ

end Englib
