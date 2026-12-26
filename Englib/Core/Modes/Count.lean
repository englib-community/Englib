/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.QuadForm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Counting the natural frequencies below a value

A structure with stiffness matrix `K` and mass matrix `M` (size `n`) has `n` vibration modes:
vectors `φ₁ … φₙ` with `K φᵢ = λᵢ M φᵢ`, scaled so that `φᵢᵀ M φⱼ` is 1 when `i = j` and 0
otherwise. Here `λᵢ = ωᵢ²`.

This module counts the modes with `λ` below a value `σ`, using only fractions and no frequency:
write `K − σ M = L D Lᵀ` with `L` lower triangular with ones on its diagonal and `D` diagonal
with no zero entry. Then **exactly as many modes have `λ < σ` as `D` has negative entries**
(Sylvester's law of inertia, proved here for this use).

With two values `σ₁ < σ₂`, this says how many natural frequencies lie between them. So it can
show, for example, that the third frequency lies between 12.1 and 12.3 Hz.

## Main definitions

* `ModeCount.ModeBasis K M`: a full set of `n` modes, scaled as above.
* `ModeCount.LDLSigned`: an exact `L D Lᵀ` factorisation, with entries of `D` of any sign.

## Main statements

* `ModeCount.card_below`: **the number of modes of any full set with `λ < σ` is the number of
  negative entries of `D`**.
* `ModeCount.card_buckle`: **the number of buckling factors below `s` is the number of negative
  entries of `D` in `K − s KG = L D Lᵀ`**.

## Implementation notes

The count is the same for every full set of modes. That a full set exists (when `K` and `M` are
symmetric and `M` is positive definite) is `ModeCount.exists_modeBasis`, in `Core.Modes.Basis`.

## Summary

- Listed as: `Core.Modes.Count`, `Core.Modes.Basis`, `Core.Modes.Shape`
- Contents: counting natural frequencies below a value; a full set of modes exists; how close a
  computed shape is
- Results: **exactly as many frequencies lie below `σ` as `K − σ M = L D Lᵀ` has negative pivots**
-/

@[expose] public section

open Matrix Module

namespace Englib

namespace ModeCount

variable {n : ℕ}

/-- A full set of vibration modes: `K φᵢ = λᵢ M φᵢ`, with `φᵢᵀ M φⱼ = 1` if `i = j`, else 0. -/
structure ModeBasis (K M : Matrix (Fin n) (Fin n) ℝ) where
  /-- The mode shapes. -/
  φ : Fin n → Fin n → ℝ
  /-- Their values `λ = ω²`. -/
  lam : Fin n → ℝ
  /-- Each is a mode. -/
  eig : ∀ i, K *ᵥ φ i = lam i • (M *ᵥ φ i)
  /-- They are scaled and orthogonal for the mass. -/
  orth : ∀ i j, φ i ⬝ᵥ (M *ᵥ φ j) = if i = j then 1 else 0

/-- An exact factorisation `A = L D Lᵀ`, `L` lower triangular with ones on its diagonal; the
entries of `D` may have any sign. -/
def LDLSigned (A L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) : Prop :=
  A = L * diagonal D * Lᵀ ∧ (∀ i j, i < j → L i j = 0) ∧ ∀ i, L i i = 1

/-! ### Two subspaces that cannot meet -/

/-- If a quadratic form is negative on `U` (except at 0) and not negative on `V`, then
`dim U + dim V ≤ n`. -/
lemma finrank_add_le (S : Matrix (Fin n) (Fin n) ℝ) (U V : Submodule ℝ (Fin n → ℝ))
    (hU : ∀ x ∈ U, x ≠ 0 → quadForm S x < 0) (hV : ∀ x ∈ V, 0 ≤ quadForm S x) :
    finrank ℝ U + finrank ℝ V ≤ n := by
  have hinf : U ⊓ V = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra h
    exact absurd (hV x hx.2) (not_le.2 (hU x hx.1 h))
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hinf, finrank_bot, add_zero] at this
  have hle := Submodule.finrank_le (U ⊔ V)
  rw [finrank_fin_fun] at hle
  omega

/-! ### The modes -/

variable {K M : Matrix (Fin n) (Fin n) ℝ}

/-- The quadratic form of `K − σ M` on a combination of modes. -/
lemma quad_modes (B : ModeBasis K M) (σ : ℝ) (c : Fin n → ℝ) :
    quadForm (K - σ • M) (∑ i, c i • B.φ i) = ∑ i, c i ^ 2 * (B.lam i - σ) := by
  have hS : (K - σ • M) *ᵥ (∑ j, c j • B.φ j) = ∑ j, (c j * (B.lam j - σ)) • (M *ᵥ B.φ j) := by
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      B.eig, smul_smul, ← sub_smul]
  rw [quadForm, hS, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_dotProduct, dotProduct_sum, dotProduct_smul, B.orth, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- The modes of any set `T` are linearly independent. -/
lemma linearIndependent_modes (B : ModeBasis K M) (T : Finset (Fin n)) :
    LinearIndependent ℝ fun i : T => B.φ i := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun x => B.φ j ⬝ᵥ (M *ᵥ x)) hc
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, B.orth,
    smul_eq_mul, Matrix.mulVec_zero, dotProduct_zero] at this
  rw [Finset.sum_eq_single j (fun b _ hb => by
    have hne : ¬ ((j : Fin n) = b) := fun h => hb (Subtype.ext h.symm)
    simp [hne]) (by simp)] at this
  simpa using this

/-- The coefficients extended by 0 outside `T`. -/
noncomputable def ext0 (T : Finset (Fin n)) (c : T → ℝ) (i : Fin n) : ℝ :=
  if h : i ∈ T then c ⟨i, h⟩ else 0

lemma ext0_out {T : Finset (Fin n)} {c : T → ℝ} {i : Fin n} (h : i ∉ T) : ext0 T c i = 0 := by
  simp [ext0, h]

lemma ext0_in {T : Finset (Fin n)} (c : T → ℝ) (i : T) : ext0 T c i = c i := by
  simp [ext0, i.property]

/-- A combination over the subset `T` is a combination over all, with 0 outside `T`. -/
lemma sum_subtype (v : Fin n → Fin n → ℝ) (T : Finset (Fin n)) (c : T → ℝ) :
    ∑ i : T, c i • v i = ∑ i, ext0 T c i • v i := by
  have h1 : ∑ i : T, c i • v i = ∑ i : T, ext0 T c i • v i :=
    Finset.sum_congr rfl fun i _ => by rw [ext0_in]
  rw [h1, Finset.sum_coe_sort T (fun i => ext0 T c i • v i)]
  exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi => by rw [ext0_out hi, zero_smul]

/-- A vector in the span of `v` over `T` is a combination with coefficients 0 outside `T`. -/
lemma mem_span_iff (v : Fin n → Fin n → ℝ) (T : Finset (Fin n)) {x : Fin n → ℝ}
    (hx : x ∈ Submodule.span ℝ (Set.range fun i : T => v i)) :
    ∃ c : T → ℝ, x = ∑ i, ext0 T c i • v i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  exact ⟨c, sum_subtype v T c⟩

/-- The span of the modes of `T` has dimension `|T|`. -/
lemma finrank_modes (B : ModeBasis K M) (T : Finset (Fin n)) :
    finrank ℝ (Submodule.span ℝ (Set.range fun i : T => B.φ i)) = T.card := by
  rw [finrank_span_eq_card (linearIndependent_modes B T), Fintype.card_coe]

/-! ### The factorisation -/

variable {A L : Matrix (Fin n) (Fin n) ℝ} {D : Fin n → ℝ}

lemma det_transpose_L (hL : ∀ i j, i < j → L i j = 0) (h1 : ∀ i, L i i = 1) : Lᵀ.det = 1 := by
  rw [det_transpose, det_of_isLowerTriangular L fun i j hij => hL i j hij]
  simp [h1]

/-- The vectors `(Lᵀ)⁻¹ eᵢ`: `Lᵀ` sends them to the unit vectors. -/
noncomputable def piv (L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Fin n → ℝ :=
  Lᵀ⁻¹ *ᵥ Pi.single i 1

lemma LT_sum_piv (hL : ∀ i j, i < j → L i j = 0) (h1 : ∀ i, L i i = 1) (c : Fin n → ℝ) :
    Lᵀ *ᵥ (∑ i, c i • piv L i) = c := by
  have hu : Lᵀ * Lᵀ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [det_transpose_L hL h1]; exact isUnit_one)
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, piv, Matrix.mulVec_mulVec, hu,
    Matrix.one_mulVec]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma linearIndependent_piv (hL : ∀ i j, i < j → L i j = 0) (h1 : ∀ i, L i i = 1)
    (T : Finset (Fin n)) : LinearIndependent ℝ fun i : T => piv L i := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := LT_sum_piv hL h1 (ext0 T c)
  rw [← sum_subtype, hc, Matrix.mulVec_zero] at this
  have := congrFun this j
  simp only [Pi.zero_apply, ext0_in] at this
  exact this.symm

lemma finrank_piv (hL : ∀ i j, i < j → L i j = 0) (h1 : ∀ i, L i i = 1) (T : Finset (Fin n)) :
    finrank ℝ (Submodule.span ℝ (Set.range fun i : T => piv L i)) = T.card := by
  rw [finrank_span_eq_card (linearIndependent_piv hL h1 T), Fintype.card_coe]

/-- The quadratic form of `L D Lᵀ` on a combination of the vectors `piv`. -/
lemma quad_piv (hA : LDLSigned A L D) (c : Fin n → ℝ) :
    quadForm A (∑ i, c i • piv L i) = ∑ i, D i * c i ^ 2 := by
  obtain ⟨he, hL, h1⟩ := hA
  rw [he, quadForm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, LT_sum_piv hL h1]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The count -/

/-- Negative on the span of `piv` over the negative pivots, except at 0. -/
lemma neg_on (hA : LDLSigned A L D) {x : Fin n → ℝ}
    (hx : x ∈ Submodule.span ℝ (Set.range fun i : (Finset.univ.filter (D · < 0)) => piv L i))
    (h0 : x ≠ 0) : quadForm A x < 0 := by
  obtain ⟨c, rfl⟩ := mem_span_iff (piv L) _ hx
  rw [quad_piv hA]
  have hle : ∀ i ∈ Finset.univ, D i * ext0 _ c i ^ 2 ≤ 0 := fun i _ => by
    by_cases h : i ∈ Finset.univ.filter (D · < 0)
    · have : D i < 0 := (Finset.mem_filter.1 h).2
      nlinarith [sq_nonneg (ext0 _ c i)]
    · rw [ext0_out h]; simp
  obtain ⟨j, hj⟩ : ∃ j, ext0 (Finset.univ.filter (D · < 0)) c j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (by simp [hc])
  have hjT : j ∈ Finset.univ.filter (D · < 0) := by
    by_contra h; exact hj (ext0_out h)
  have hD : D j < 0 := (Finset.mem_filter.1 hjT).2
  have hlt : D j * ext0 _ c j ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hD (by positivity)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have := Finset.sum_nonpos (s := Finset.univ.erase j) fun i _ => hle i (Finset.mem_univ i)
  linarith

/-- Not negative on the span of the modes with `σ ≤ λ`. -/
lemma nonneg_on (B : ModeBasis K M) {σ : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ Submodule.span ℝ
      (Set.range fun i : (Finset.univ.filter (σ ≤ B.lam ·)) => B.φ i)) :
    0 ≤ quadForm (K - σ • M) x := by
  obtain ⟨c, rfl⟩ := mem_span_iff B.φ _ hx
  rw [quad_modes]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases h : i ∈ Finset.univ.filter (σ ≤ B.lam ·)
  · have : σ ≤ B.lam i := (Finset.mem_filter.1 h).2
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · rw [ext0_out h]; simp

/-- Not positive on the span of the modes with `λ < σ`. -/
lemma nonpos_on (B : ModeBasis K M) {σ : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ Submodule.span ℝ
      (Set.range fun i : (Finset.univ.filter (B.lam · < σ)) => B.φ i)) :
    quadForm (K - σ • M) x ≤ 0 := by
  obtain ⟨c, rfl⟩ := mem_span_iff B.φ _ hx
  rw [quad_modes]
  refine Finset.sum_nonpos fun i _ => ?_
  by_cases h : i ∈ Finset.univ.filter (B.lam · < σ)
  · have : B.lam i < σ := (Finset.mem_filter.1 h).2
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  · rw [ext0_out h]; simp

/-- Positive on the span of `piv` over the positive pivots, except at 0. -/
lemma pos_on (hA : LDLSigned A L D) {x : Fin n → ℝ}
    (hx : x ∈ Submodule.span ℝ (Set.range fun i : (Finset.univ.filter (0 < D ·)) => piv L i))
    (h0 : x ≠ 0) : 0 < quadForm A x := by
  obtain ⟨c, rfl⟩ := mem_span_iff (piv L) _ hx
  rw [quad_piv hA]
  have hle : ∀ i ∈ Finset.univ, 0 ≤ D i * ext0 _ c i ^ 2 := fun i _ => by
    by_cases h : i ∈ Finset.univ.filter (0 < D ·)
    · have : 0 < D i := (Finset.mem_filter.1 h).2
      positivity
    · rw [ext0_out h]; simp
  obtain ⟨j, hj⟩ : ∃ j, ext0 (Finset.univ.filter (0 < D ·)) c j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (by simp [hc])
  have hjT : j ∈ Finset.univ.filter (0 < D ·) := by
    by_contra h; exact hj (ext0_out h)
  have hD : 0 < D j := (Finset.mem_filter.1 hjT).2
  have hlt : 0 < D j * ext0 _ c j ^ 2 := mul_pos hD (by positivity)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have := Finset.sum_nonneg (s := Finset.univ.erase j) fun i _ => hle i (Finset.mem_univ i)
  linarith

/-- **Sylvester's count**: if `K − σ M = L D Lᵀ` with no zero entry in `D`, then in any full set
of modes, exactly as many have `λ < σ` as `D` has negative entries. -/
theorem card_below (B : ModeBasis K M) {σ : ℝ} (hA : LDLSigned (K - σ • M) L D)
    (hD : ∀ i, D i ≠ 0) :
    (Finset.univ.filter (B.lam · < σ)).card = (Finset.univ.filter (D · < 0)).card := by
  have hL := hA.2.1
  have h1 := hA.2.2
  -- Negative pivots and modes with `σ ≤ λ` share no direction.
  have e1 := finrank_add_le (K - σ • M) _ _ (fun x hx h0 => neg_on hA hx h0)
    (fun x hx => nonneg_on B hx)
  rw [finrank_piv hL h1, finrank_modes] at e1
  -- Positive pivots and modes with `λ < σ` share no direction.
  have e2 := finrank_add_le (-(K - σ • M))
    (Submodule.span ℝ (Set.range fun i : (Finset.univ.filter (0 < D ·)) => piv L i))
    (Submodule.span ℝ (Set.range fun i : (Finset.univ.filter (B.lam · < σ)) => B.φ i))
    (fun x hx h0 => by
      have := pos_on hA hx h0
      simp only [quadForm, Matrix.neg_mulVec, dotProduct_neg] at this ⊢
      linarith)
    (fun x hx => by
      have := nonpos_on (σ := σ) B hx
      simp only [quadForm, Matrix.neg_mulVec, dotProduct_neg] at this ⊢
      linarith)
  rw [finrank_piv hL h1, finrank_modes] at e2
  have c1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => B.lam i < σ)
  have c2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => D i < 0)
  have f1 : Finset.univ.filter (fun i => ¬ B.lam i < σ) = Finset.univ.filter (σ ≤ B.lam ·) := by
    ext i; simp
  have f2 : Finset.univ.filter (fun i => ¬ D i < 0) = Finset.univ.filter (0 < D ·) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (Ne.symm (hD i)), le_of_lt⟩
  rw [f1] at c1
  rw [f2] at c2
  simp only [Finset.card_univ, Fintype.card_fin] at c1 c2
  omega

/-! ### Buckling factors -/

/-- **Counting buckling factors.** `K` is the stiffness matrix and `KG` the geometric stiffness of
a reference load; at the load factor `μ` the stiffness is `K − μ KG`. Take a full set of modes of
the pair `(−KG, K)`: `−KG φᵢ = λᵢ K φᵢ`. When `λᵢ < 0`, shape `i` buckles at the load factor
`1 / (−λᵢ)`. When `λᵢ ≥ 0`, the load does not soften that shape, and it never buckles.

If `s > 0` and `K − s KG = L D Lᵀ` with no zero entry in `D`, then the number of shapes that
buckle at a factor below `s` is the number of negative entries of `D`. -/
theorem card_buckle {K KG : Matrix (Fin n) (Fin n) ℝ} (B : ModeBasis (-KG) K) {s : ℝ}
    (hs : 0 < s) (hA : LDLSigned (K - s • KG) L D) (hD : ∀ i, D i ≠ 0) :
    (Finset.univ.filter fun i => B.lam i < 0 ∧ 1 / (-B.lam i) < s).card =
      (Finset.univ.filter (D · < 0)).card := by
  have hd : diagonal (fun i => D i / s) = (1 / s) • diagonal D := by
    ext i j
    by_cases h : i = j <;> simp [h, div_eq_inv_mul]
  have hA' : LDLSigned (-KG - (-(1 / s)) • K) L (fun i => D i / s) := by
    refine ⟨?_, hA.2.1, hA.2.2⟩
    have e : -KG - (-(1 / s)) • K = (1 / s) • (K - s • KG) := by
      rw [smul_sub, smul_smul, one_div, inv_mul_cancel₀ hs.ne', one_smul, neg_smul,
        sub_neg_eq_add]
      abel
    rw [e, hA.1, hd, Matrix.mul_smul, Matrix.smul_mul]
  have := card_below B hA' fun i => div_ne_zero (hD i) hs.ne'
  convert this using 2
  · ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, h1⟩
      rw [div_lt_iff₀ (neg_pos.2 h0)] at h1
      have : 1 / s < -B.lam i := by rw [div_lt_iff₀ hs]; linarith
      linarith
    · intro h
      have h' : B.lam i * s < -1 := by
        have : 1 / s < -B.lam i := by linarith
        rw [div_lt_iff₀ hs] at this
        linarith
      have h0 : B.lam i < 0 := by nlinarith
      refine ⟨h0, ?_⟩
      rw [div_lt_iff₀ (neg_pos.2 h0)]
      linarith
  · ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => div_neg_of_neg_of_pos h hs, fun h => by
      by_contra h'
      exact absurd h (not_lt.2 (div_nonneg (not_lt.1 h') hs.le))⟩

end ModeCount

end Englib
