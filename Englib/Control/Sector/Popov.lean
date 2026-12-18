/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Englib.Control.Sector.Continuous
public import Englib.Control.Sector.Popov.Defs

/-!
# The Popov criterion: memoryless sector nonlinearities in continuous time

The circle criterion (`Englib.Control.Sector.Continuous`) covers every nonlinearity in a
sector, even one that changes with time; for that reason it is often conservative. When each
nonlinearity is **memoryless and time-invariant**, `φᵢ(t) = fᵢ(yᵢ(t))` with a fixed continuous
`fᵢ` in the sector `[0, kᵢ]` (`0 ≤ fᵢ(s) s ≤ kᵢ s²`), the **Lur'e–Postnikov function**
`V(x) = xᵀ P x + 2 Σᵢ ηᵢ Fᵢ(yᵢ)`, `Fᵢ(y) = ∫₀^y fᵢ`, with `ηᵢ ≥ 0`, proves more.

A **Popov certificate** gives `P`, `ε > 0`, `α > 0`, `ηᵢ ≥ 0`, `τᵢ ≥ 0`, the slopes `kᵢ ≥ 0`
and factorisations proving `P − ε I ≽ 0` and `M ≽ 0`, where
`M = [[−(AᵀP + PA) − 2α Q, −PB − AᵀCᵀN − Cᵀ T_k / 2], [·, T − NCB − BᵀCᵀN]]`,
`N = diag(η)`, `T = diag(τ)`, `T_k = diag(τᵢ kᵢ)` and `Q = P + Cᵀ diag(ηᵢ kᵢ) C`. Then along
every motion `V̇ ≤ −2α xᵀQx ≤ −2α V`, so `V` decays like `e^{−2αt}`.

## Main definitions

* `Lure.popovMatrix`: the matrix `M` above; `Lure.popovBound`: the matrix `Q`.
* `Lure.PopovCert`, `Lure.PopovCert.Valid` (decidable over `ℚ`).
* `Lure.popovV`: the Lur'e–Postnikov function.

## Main statements

* `Lure.quadForm_popovMatrix`: `(x, φ)ᵀ M (x, φ) = −V̇ − 2α xᵀQx − Σᵢ τᵢ φᵢ (kᵢ yᵢ − φᵢ)`.
* `Lure.PopovCert.Valid.deriv_le`: `V̇ ≤ −2α xᵀQx` when every `φᵢ` is in `[0, kᵢ]`.
* Over `ℝ`, along every motion `ẋ = A x + B f(C x)` with continuous `fᵢ` in their sectors:
  `Valid.decay` (`V(x(t)) ≤ e^{−2αt} V(x(0))`), `Valid.sq_le_inv`
  (`x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} x(0)ᵀ Q x(0)`) and `Valid.tendsto_zero`.

## Implementation notes

The nonlinearity must not depend on time or on the past, and must be continuous (for the
derivative of `Fᵢ(yᵢ(t))`); only the sector `[0, kᵢ]` is used. With `η = 0` this is the circle
criterion for the sector `[0, k]`. The condition is sufficient, not necessary.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

Lur'e system, absolute stability, Popov criterion, Lur'e–Postnikov function, sector
nonlinearity, saturation, continuous time, S-procedure

## Summary

- Contents: a loop with a fixed, continuous nonlinearity `f(y)` in the sector `[0, k]`: `ẋ = A x + B
  f(C x)`
- Results: Lur'e–Postnikov function `xᵀPx + 2Σηᵢ∫₀^{yᵢ}fᵢ`; `V̇ ≤ −2αV`, decay, per-state bounds,
  convergence (Popov criterion)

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

/-- The bound `Q = P + Cᵀ diag(ηᵢ kᵢ) C` on the Lur'e–Postnikov function. -/
def popovBound (G : Lure K σ ι) (P : Matrix σ σ K) (eta k : ι → K) : Matrix σ σ K :=
  P + G.Cᵀ * diagonal (fun i => eta i * k i) * G.C

/-- The Popov matrix of `G` for `P`, `α`, `η`, `τ` and the slopes `k` (see the module
docstring). -/
def popovMatrix (G : Lure K σ ι) (P : Matrix σ σ K) (alpha : K) (eta tau k : ι → K) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) K :=
  fromBlocks (-(G.Aᵀ * P + P * G.A) - (2 * alpha) • popovBound G P eta k)
    (-(P * G.B) - G.Aᵀ * G.Cᵀ * diagonal eta -
      (1 / 2 : K) • (G.Cᵀ * diagonal (fun i => tau i * k i)))
    (-(G.Bᵀ * P) - diagonal eta * G.C * G.A -
      (1 / 2 : K) • (diagonal (fun i => tau i * k i) * G.C))
    (diagonal tau - diagonal eta * G.C * G.B - G.Bᵀ * G.Cᵀ * diagonal eta)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `v ⬝ (diag d · w) = Σᵢ dᵢ vᵢ wᵢ`. -/
private lemma dot_diag'' (d v w : ι → K) :
    v ⬝ᵥ (diagonal d *ᵥ w) = ∑ i, d i * v i * w i := by
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq σ] in
/-- The quadratic form of the Popov matrix: with `v = A x + B φ`, `y = C x`,
`(x, φ)ᵀ M (x, φ) = −(vᵀPx + xᵀPv + 2 Σᵢ ηᵢ φᵢ (C v)ᵢ) − 2α xᵀQx − Σᵢ τᵢ φᵢ (kᵢ yᵢ − φᵢ)`. -/
theorem quadForm_popovMatrix (G : Lure K σ ι) (P : Matrix σ σ K) (alpha : K)
    (eta tau k : ι → K) (x : σ → K) (φ : ι → K) :
    quadForm (popovMatrix G P alpha eta tau k) (Sum.elim x φ) =
      -(G.step x φ ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ G.step x φ) +
          2 * ∑ i, eta i * φ i * (G.C *ᵥ G.step x φ) i) -
        2 * alpha * quadForm (popovBound G P eta k) x -
        ∑ i, tau i * (φ i * (k i * (G.C *ᵥ x) i - φ i)) := by
  simp only [quadForm, popovMatrix, popovBound, step, fromBlocks_mulVec,
    sumElim_dotProduct_sumElim, sub_mulVec, add_mulVec, neg_mulVec, smul_mulVec,
    ← mulVec_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
    add_dotProduct, mulVec_add, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose, dot_diag'']
  have e1 : ∑ i, tau i * (φ i * (k i * (G.C *ᵥ x) i - φ i)) =
      ∑ i, tau i * k i * (G.C *ᵥ x) i * φ i - ∑ i, tau i * φ i * φ i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, tau i * k i * φ i * (G.C *ᵥ x) i =
      ∑ i, tau i * k i * (G.C *ᵥ x) i * φ i := sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, eta i * φ i * (G.C *ᵥ G.A *ᵥ x + G.C *ᵥ G.B *ᵥ φ) i =
      ∑ i, eta i * (G.C *ᵥ G.A *ᵥ x) i * φ i + ∑ i, eta i * φ i * (G.C *ᵥ G.B *ᵥ φ) i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  have e4 : ∑ i, eta i * φ i * (G.C *ᵥ G.A *ᵥ x) i =
      ∑ i, eta i * (G.C *ᵥ G.A *ᵥ x) i * φ i := sum_congr rfl fun i _ => by ring
  have e5 : ∑ i, eta i * (G.C *ᵥ G.B *ᵥ φ) i * φ i =
      ∑ i, eta i * φ i * (G.C *ᵥ G.B *ᵥ φ) i := sum_congr rfl fun i _ => by ring
  rw [e1, e3]
  simp only [e2, e4, e5, dotProduct_comm (G.B *ᵥ φ) (P *ᵥ x)]
  ring

omit [DecidableEq σ] [LinearOrder K] [IsStrictOrderedRing K] in
/-- `xᵀ Q x = xᵀ P x + Σᵢ ηᵢ kᵢ yᵢ²`, `y = C x`. -/
theorem quadForm_popovBound (G : Lure K σ ι) (P : Matrix σ σ K) (eta k : ι → K)
    (x : σ → K) :
    quadForm (popovBound G P eta k) x =
      quadForm P x + ∑ i, eta i * k i * (G.C *ᵥ x) i * (G.C *ᵥ x) i := by
  simp only [quadForm, popovBound, add_mulVec, ← mulVec_mulVec, dotProduct_add]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose, dot_diag'']

end Field

/-- A Popov certificate: `P`, `ε`, `α`, the weights `η` of the integral terms, the
multipliers `τ`, the slopes `k` of the sectors `[0, k]`, and `LDLᵀ` factorisations of
`P − ε I` and of the Popov matrix. -/
structure PopovCert (σ ι K : Type) where
  /-- The quadratic part of the Lur'e–Postnikov function. -/
  P : Matrix σ σ K
  /-- Lower bound: `P ≽ ε I`. -/
  eps : K
  /-- The decay rate: `V̇ ≤ −2α V`. -/
  alpha : K
  /-- The weights `ηᵢ ≥ 0` of the integral terms `2 ηᵢ ∫₀^{yᵢ} fᵢ`. -/
  eta : ι → K
  /-- The multipliers `τᵢ ≥ 0`, one per channel. -/
  tau : ι → K
  /-- The slopes `kᵢ ≥ 0`: channel `i` is in the sector `[0, kᵢ]`. -/
  k : ι → K
  /-- Factor of `P − ε I`. -/
  L₁ : Matrix σ σ K
  /-- Diagonal for `P − ε I`. -/
  D₁ : σ → K
  /-- Factor of the Popov matrix. -/
  L₂ : Matrix (σ ⊕ ι) (σ ⊕ ι) K
  /-- Diagonal for the Popov matrix. -/
  D₂ : σ ⊕ ι → K

namespace PopovCert

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Validity of a Popov certificate for `G`. -/
def Valid (G : Lure K σ ι) (c : PopovCert σ ι K) : Prop :=
  0 < c.eps ∧ 0 < c.alpha ∧ (∀ i, 0 ≤ c.eta i ∧ 0 ≤ c.tau i ∧ 0 ≤ c.k i) ∧
    PSDCert (c.P - c.eps • 1) c.L₁ c.D₁ ∧
    PSDCert (popovMatrix G c.P c.alpha c.eta c.tau c.k) c.L₂ c.D₂

instance (G : Lure K σ ι) (c : PopovCert σ ι K) : Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

variable {G : Lure K σ ι} {c : PopovCert σ ι K}

/-- `ε |x|² ≤ xᵀ P x`. -/
theorem Valid.lower (h : c.Valid G) (x : σ → K) : c.eps * (x ⬝ᵥ x) ≤ quadForm c.P x := by
  have := h.2.2.2.1.nonneg x
  rw [quadForm_sub, quadForm_smul, quadForm_one] at this
  linarith

/-- `0 ≤ xᵀ P x`. -/
theorem Valid.quadForm_nonneg (h : c.Valid G) (x : σ → K) : 0 ≤ quadForm c.P x :=
  le_trans (mul_nonneg h.1.le (sum_nonneg fun i _ => mul_self_nonneg (x i))) (h.lower x)

omit [IsStrictOrderedRing K] in
/-- `P` is symmetric (from the factorisation of `P − ε I`). -/
theorem Valid.symm (h : c.Valid G) : c.Pᵀ = c.P := by
  have e := PSDCert.transpose_eq h.2.2.2.1
  rw [transpose_sub, transpose_smul, transpose_one] at e
  exact sub_left_inj.mp e

/-- **The Popov inequality**: if each `φᵢ` is in `[0, kᵢ]` at `yᵢ = (C x)ᵢ`, then with
`v = A x + B φ`, `vᵀPx + xᵀPv + 2 Σᵢ ηᵢ φᵢ (C v)ᵢ ≤ −2α xᵀQx`. The left side is the
derivative of the Lur'e–Postnikov function when `φᵢ = fᵢ(yᵢ)`. -/
theorem Valid.deriv_le (h : c.Valid G) (x : σ → K) {φ : ι → K}
    (hφ : ∀ i, InSector 0 (c.k i) ((G.C *ᵥ x) i) (φ i)) :
    G.step x φ ⬝ᵥ (c.P *ᵥ x) + x ⬝ᵥ (c.P *ᵥ G.step x φ) +
        2 * ∑ i, c.eta i * φ i * (G.C *ᵥ G.step x φ) i ≤
      -(2 * c.alpha) * quadForm (popovBound G c.P c.eta c.k) x := by
  have hM := h.2.2.2.2.nonneg (Sum.elim x φ)
  rw [quadForm_popovMatrix] at hM
  have hs : 0 ≤ ∑ i, c.tau i * (φ i * (c.k i * (G.C *ᵥ x) i - φ i)) :=
    sum_nonneg fun i _ => mul_nonneg (h.2.2.1 i).2.1 (by
      have := hφ i
      unfold InSector at this
      nlinarith)
  linarith

end Field

/-- The certificate cast from `ℚ` to `ℝ`. -/
def castRat (c : PopovCert σ ι ℚ) : PopovCert σ ι ℝ :=
  ⟨c.P.map Rat.cast, c.eps, c.alpha, fun i => (c.eta i : ℝ), fun i => (c.tau i : ℝ),
    fun i => (c.k i : ℝ), c.L₁.map Rat.cast, fun i => (c.D₁ i : ℝ), c.L₂.map Rat.cast,
    fun i => (c.D₂ i : ℝ)⟩

/-- A certificate checked over `ℚ` is valid over `ℝ` after casting. -/
theorem Valid.map_rat {G : Lure ℚ σ ι} {c : PopovCert σ ι ℚ} (h : c.Valid G) :
    c.castRat.Valid G.castRat := by
  obtain ⟨he, ha, hi, h1, h2⟩ := h
  refine ⟨by simp only [castRat]; exact_mod_cast he, by simp only [castRat]; exact_mod_cast ha,
    fun i => ⟨by simp only [castRat]; exact_mod_cast (hi i).1,
      by simp only [castRat]; exact_mod_cast (hi i).2.1,
      by simp only [castRat]; exact_mod_cast (hi i).2.2⟩, ?_, ?_⟩
  · have := h1.map_rat (K := ℝ)
    convert this using 1
    · ext i j
      simp [castRat, Matrix.sub_apply, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    · rfl
    · rfl
  · have := h2.map_rat (K := ℝ)
    convert this using 1
    · ext (i | i) (j | j) <;>
        simp [popovMatrix, popovBound, castRat, Lure.castRat, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.diagonal_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    · rfl
    · rfl

end PopovCert

section Real

/-- The primitive `F(y) = ∫₀^y f` of a nonlinearity `f`. -/
noncomputable def primitive (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, f s

/-- A continuous `f` in the sector `[0, k]` has `0 ≤ ∫₀^y f ≤ k y² / 2`. -/
theorem primitive_bounds {f : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k) (hf : Continuous f)
    (hs : ∀ s, InSector 0 k s (f s)) (y : ℝ) :
    0 ≤ primitive f y ∧ primitive f y ≤ k * y ^ 2 / 2 := by
  have pos : ∀ s, 0 ≤ s → 0 ≤ f s ∧ f s ≤ k * s := fun s h0 => by
    have := hs s
    unfold InSector at this
    constructor <;> nlinarith [mul_nonneg hk h0]
  have neg : ∀ s, s ≤ 0 → k * s ≤ f s ∧ f s ≤ 0 := fun s h0 => by
    have := hs s
    unfold InSector at this
    constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hk h0]
  have hfi : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hf.intervalIntegrable a b
  have hki : ∀ a b : ℝ, IntervalIntegrable (fun s => k * s) MeasureTheory.volume a b :=
    fun a b => (continuous_const.mul continuous_id).intervalIntegrable a b
  have hlin : ∀ a b : ℝ, ∫ s in a..b, k * s = k * ((b ^ 2 - a ^ 2) / 2) := fun a b => by
    rw [intervalIntegral.integral_const_mul, integral_id]
  unfold primitive
  rcases le_total 0 y with hy | hy
  · refine ⟨intervalIntegral.integral_nonneg hy fun s hs => (pos s hs.1).1, ?_⟩
    have := intervalIntegral.integral_mono_on hy (hfi 0 y) (hki 0 y)
      fun s hs => (pos s hs.1).2
    rw [hlin] at this
    linarith
  · rw [intervalIntegral.integral_symm]
    have h1 := intervalIntegral.integral_mono_on hy (hfi y 0)
      (continuous_const.intervalIntegrable y 0) fun s hs => (neg s hs.2).2
    have h2 := intervalIntegral.integral_mono_on hy (hki y 0) (hfi y 0)
      fun s hs => (neg s hs.2).1
    rw [hlin] at h2
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at h1
    constructor <;> nlinarith

/-- The Lur'e–Postnikov function `V(x) = xᵀPx + 2 Σᵢ ηᵢ ∫₀^{yᵢ} fᵢ`, `y = C x`. -/
noncomputable def popovV (G : Lure ℝ σ ι) (P : Matrix σ σ ℝ) (eta : ι → ℝ)
    (f : ι → ℝ → ℝ) (x : σ → ℝ) : ℝ :=
  quadForm P x + 2 * ∑ i, eta i * primitive (f i) ((G.C *ᵥ x) i)

omit [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
/-- The derivative of `t ↦ (C x(t))ᵢ`. -/
theorem hasDerivAt_mulVec_apply {τ : Type} (C : Matrix τ σ ℝ) {x : ℝ → σ → ℝ}
    {v : σ → ℝ} {t : ℝ} (hx : HasDerivAt x v t) (i : τ) :
    HasDerivAt (fun s => (C *ᵥ x s) i) ((C *ᵥ v) i) t := by
  simp only [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 hx j).const_mul (C i j)

namespace PopovCert

variable {G : Lure ℝ σ ι} {c : PopovCert σ ι ℝ} {f : ι → ℝ → ℝ}

/-- `xᵀPx ≤ V(x) ≤ xᵀQx` for continuous nonlinearities in their sectors. -/
theorem Valid.popovV_bounds (h : c.Valid G) (hfc : ∀ i, Continuous (f i))
    (hf : ∀ i s, InSector 0 (c.k i) s (f i s)) (x : σ → ℝ) :
    quadForm c.P x ≤ popovV G c.P c.eta f x ∧
      popovV G c.P c.eta f x ≤ quadForm (popovBound G c.P c.eta c.k) x := by
  rw [quadForm_popovBound]
  unfold popovV
  have hb := fun i => primitive_bounds (h.2.2.1 i).2.2 (hfc i) (hf i) ((G.C *ᵥ x) i)
  constructor
  · have : 0 ≤ ∑ i, c.eta i * primitive (f i) ((G.C *ᵥ x) i) :=
      sum_nonneg fun i _ => mul_nonneg (h.2.2.1 i).1 (hb i).1
    linarith
  · have : 2 * ∑ i, c.eta i * primitive (f i) ((G.C *ᵥ x) i) ≤
        ∑ i, c.eta i * c.k i * (G.C *ᵥ x) i * (G.C *ᵥ x) i := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_left (hb i).2 (h.2.2.1 i).1
        nlinarith
    linarith

/-- **Exponential decay of the Lur'e–Postnikov function**: along every motion
`ẋ(t) = A x(t) + B f(C x(t))` with continuous `fᵢ` in the sectors `[0, kᵢ]`,
`V(x(t)) ≤ e^{−2αt} V(x(0))` for `t ≥ 0`. -/
theorem Valid.decay (h : c.Valid G) (hfc : ∀ i, Continuous (f i))
    (hf : ∀ i s, InSector 0 (c.k i) s (f i s)) {x : ℝ → σ → ℝ}
    (hx : ∀ t, HasDerivAt x (G.step (x t) (fun i => f i ((G.C *ᵥ x t) i))) t) {t : ℝ}
    (ht : 0 ≤ t) :
    popovV G c.P c.eta f (x t) ≤ Real.exp (-(2 * c.alpha) * t) * popovV G c.P c.eta f (x 0) := by
  set φ := fun r => fun i => f i ((G.C *ᵥ x r) i)
  set V := fun r => popovV G c.P c.eta f (x r)
  have hV : ∀ r, HasDerivAt V (G.step (x r) (φ r) ⬝ᵥ (c.P *ᵥ x r) +
      x r ⬝ᵥ (c.P *ᵥ G.step (x r) (φ r)) +
        2 * ∑ i, c.eta i * φ r i * (G.C *ᵥ G.step (x r) (φ r)) i) r := fun r => by
    have hy := fun i => hasDerivAt_mulVec_apply G.C (hx r) i
    have hF := fun i => ((hfc i).integral_hasStrictDerivAt 0 _).hasDerivAt.comp r (hy i)
    have hs := HasDerivAt.fun_sum (u := univ) fun i _ => (hF i).const_mul (c.eta i)
    have := (hasDerivAt_quadForm c.P (hx r)).add (hs.const_mul 2)
    convert this using 1
    · rfl
    · congr 2
      exact sum_congr rfl fun i _ => mul_assoc _ _ _
  set g := fun r => Real.exp (r * (2 * c.alpha)) * V r
  have hg : ∀ r, HasDerivAt g (Real.exp (r * (2 * c.alpha)) * (2 * c.alpha) * V r +
      Real.exp (r * (2 * c.alpha)) * (G.step (x r) (φ r) ⬝ᵥ (c.P *ᵥ x r) +
        x r ⬝ᵥ (c.P *ᵥ G.step (x r) (φ r)) +
          2 * ∑ i, c.eta i * φ r i * (G.C *ᵥ G.step (x r) (φ r)) i)) r :=
    fun r => ((hasDerivAt_mul_const (2 * c.alpha)).exp).mul (hV r)
  have hanti : Antitone g :=
    antitone_of_hasDerivAt_nonpos hg fun r => by
      have hd := h.deriv_le (x r) (φ := φ r) fun i => hf i _
      have hb := (h.popovV_bounds hfc hf (x r)).2
      have he := Real.exp_pos (r * (2 * c.alpha))
      have ha := h.2.1
      simp only [Pi.zero_apply]
      have : (2 * c.alpha) * V r ≤ (2 * c.alpha) * quadForm (popovBound G c.P c.eta c.k) (x r) :=
        mul_le_mul_of_nonneg_left hb (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hd he.le, mul_le_mul_of_nonneg_left this he.le]
  have := hanti ht
  simp only [g, zero_mul, Real.exp_zero, one_mul] at this
  rw [show -(2 * c.alpha) * t = -(t * (2 * c.alpha)) by ring, Real.exp_neg,
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact this

/-- **Per-state bound**: under the same conditions, with `P · Pinv = 1`,
`x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} x(0)ᵀ Q x(0)` for `t ≥ 0`. -/
theorem Valid.sq_le_inv (h : c.Valid G) (hfc : ∀ i, Continuous (f i))
    (hf : ∀ i s, InSector 0 (c.k i) s (f i s)) {Pinv : Matrix σ σ ℝ} (hG : c.P * Pinv = 1)
    {x : ℝ → σ → ℝ}
    (hx : ∀ t, HasDerivAt x (G.step (x t) (fun i => f i ((G.C *ᵥ x t) i))) t) {t : ℝ}
    (ht : 0 ≤ t) (i : σ) :
    x t i ^ 2 ≤ Pinv i i *
      (Real.exp (-(2 * c.alpha) * t) * quadForm (popovBound G c.P c.eta c.k) (x 0)) := by
  have h1 := sq_le_inv_mul_quadForm h.symm h.quadForm_nonneg hG (x t) i
  have hd := (h.popovV_bounds hfc hf (x t)).1.trans (h.decay hfc hf hx ht)
  have h0 := (h.popovV_bounds hfc hf (x 0)).2
  have hP := inv_diag_nonneg h.quadForm_nonneg hG i
  have hq := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (-(2 * c.alpha) * t)).le
  exact h1.trans (mul_le_mul_of_nonneg_left (hd.trans hq) hP)

/-- **Transient bound**: under the same conditions,
`x(t)ᵢ² ≤ e^{−2αt} x(0)ᵀ Q x(0) / ε` for `t ≥ 0`. -/
theorem Valid.sq_le (h : c.Valid G) (hfc : ∀ i, Continuous (f i))
    (hf : ∀ i s, InSector 0 (c.k i) s (f i s)) {x : ℝ → σ → ℝ}
    (hx : ∀ t, HasDerivAt x (G.step (x t) (fun i => f i ((G.C *ᵥ x t) i))) t) {t : ℝ}
    (ht : 0 ≤ t) (i : σ) :
    x t i ^ 2 ≤
      Real.exp (-(2 * c.alpha) * t) * quadForm (popovBound G c.P c.eta c.k) (x 0) / c.eps := by
  have hi : x t i ^ 2 ≤ x t ⬝ᵥ x t := by
    rw [sq]
    exact single_le_sum (f := fun j => x t j * x t j) (fun j _ => mul_self_nonneg _)
      (mem_univ i)
  have hd := (h.popovV_bounds hfc hf (x t)).1.trans (h.decay hfc hf hx ht)
  have h0 := (h.popovV_bounds hfc hf (x 0)).2
  have hq := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (-(2 * c.alpha) * t)).le
  rw [le_div_iff₀ h.1]
  calc x t i ^ 2 * c.eps ≤ (x t ⬝ᵥ x t) * c.eps := mul_le_mul_of_nonneg_right hi h.1.le
    _ = c.eps * (x t ⬝ᵥ x t) := mul_comm _ _
    _ ≤ quadForm c.P (x t) := h.lower _
    _ ≤ _ := hd.trans hq

/-- **Convergence**: every such motion goes to `0`. -/
theorem Valid.tendsto_zero (h : c.Valid G) (hfc : ∀ i, Continuous (f i))
    (hf : ∀ i s, InSector 0 (c.k i) s (f i s)) {x : ℝ → σ → ℝ}
    (hx : ∀ t, HasDerivAt x (G.step (x t) (fun i => f i ((G.C *ᵥ x t) i))) t) (i : σ) :
    Tendsto (fun t => x t i) atTop (𝓝 0) := by
  set C := quadForm (popovBound G c.P c.eta c.k) (x 0) / c.eps
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * c.alpha) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith [h.2.1]))
  have hC : Tendsto (fun t : ℝ => Real.exp (-(2 * c.alpha) * t) * C) atTop (𝓝 0) := by
    simpa using hexp.mul_const C
  have hsq : Tendsto (fun t => x t i ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
      (Eventually.of_forall fun t => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := h.sq_le hfc hf hx ht i
    simp only [C]
    linarith [this, show Real.exp (-(2 * c.alpha) * t) *
        quadForm (popovBound G c.P c.eta c.k) (x 0) / c.eps =
      Real.exp (-(2 * c.alpha) * t) * (quadForm (popovBound G c.P c.eta c.k) (x 0) / c.eps)
        by ring]
  have habs : Tendsto (fun t => |x t i|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs

end PopovCert

end Real

end Lure

namespace LureQ

variable {n m : ℕ}

/-- The checker's `popovBound` (over `ℚ`, in `Defs`, written by hand) is `Lure.popovBound`. -/
theorem popovBound_eq (G : LureQ n m) (P : Fin n → Fin n → ℚ) (eta k : Fin m → ℚ) :
    G.popovBound P eta k = MatQ.ofMat (Lure.popovBound G.toLure P eta k) := by
  simp only [LureQ.popovBound, MatQ.mul_eq, MatQ.transpose_eq, MatQ.diagonal_eq, MatQ.add_eq]
  rfl

/-- The checker's `popovMatrix` (over `ℚ`, in `Defs`, written by hand) is `Lure.popovMatrix`. -/
theorem popovMatrix_eq (G : LureQ n m) (P : Fin n → Fin n → ℚ) (alpha : ℚ)
    (eta tau k : Fin m → ℚ) :
    G.popovMatrix P alpha eta tau k =
      MatQ.ofMat (Lure.popovMatrix G.toLure P alpha eta tau k) := by
  simp only [LureQ.popovMatrix, popovBound_eq, MatQ.mul_eq, MatQ.transpose_eq,
    MatQ.diagonal_eq, MatQ.add_eq, MatQ.sub_eq, MatQ.smul_eq, MatQ.neg_eq, MatQ.fromBlocks_eq]
  rfl

end LureQ

namespace PopovCertQ

variable {n m : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : PopovCertQ n m) : Lure.PopovCert (Fin n) (Fin m) ℚ :=
  { P := c.P, eps := c.eps, alpha := c.alpha, eta := c.eta, tau := c.tau, k := c.k,
    L₁ := c.L₁, D₁ := c.D₁, L₂ := c.L₂, D₂ := c.D₂ }

/-- The checker's `PopovCertQ.Valid` (over `ℚ`, in `Defs`, written by hand) is
`Lure.PopovCert.Valid`. -/
theorem valid_iff {G : LureQ n m} {c : PopovCertQ n m} :
    c.Valid G ↔ c.toCert.Valid G.toLure := by
  simp only [PopovCertQ.Valid, Lure.PopovCert.Valid, toCert, LureQ.popovMatrix_eq,
    MatQ.sub_eq, MatQ.smul_eq, MatQ.one_eq, MatQ.psdCert_iff]

end PopovCertQ

end Englib
