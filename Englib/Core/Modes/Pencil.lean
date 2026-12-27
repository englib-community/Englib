/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Modes.Basis
public import Englib.Core.Modes.Shape

/-!
# Critical values of a pair of matrices, counted, for a whole range of stiffness

A stiffness matrix `K` (positive definite) is weakened by a load: at the load `s` the stiffness is
`K − s N`. A value `s > 0` is **critical** when `K x = s N x` for some `x ≠ 0`. Buckling loads are
critical values (`N` is the geometric stiffness), and so are the critical speeds of a rotor (`s` is
the square of the speed). `N` need not be positive.

This module shows that a whole range `[s₁, s₂]` holds no critical value, and that another range
holds one, from the signs of two exact factorisations `L D Lᵀ`. The stiffness may be known only
between two matrices `K₁ ≤ K ≤ K₂`: stiffer means higher critical values, so the factorisations of
`K₂` at one end and of `K₁` at the other are enough for every `K` between them.

## Main statements

* `ModeCount.exists_modeBasis_posDef`: a full set of modes exists for every symmetric `K` and every
  symmetric positive definite `M`, without a factorisation given.
* `ModeCount.card_neg_le`, `ModeCount.le_card_neg`: the number of critical values below `s`, bounded
  by the negative pivots of `K₂ − s N` and of `K₁ − s N`.
* `ModeCount.no_critical`: **with the same number of negative pivots at both ends, no value of the
  range is critical**, for every stiffness between `K₁` and `K₂`.
* `ModeCount.exists_critical`: with more negative pivots at the upper end, the range holds a
  critical value.

## Tags

eigenvalue, pencil, Sylvester, inertia, critical speed, buckling, monotone

## Summary

- Listed as: `Core.Modes.Pencil`
- Contents: critical values of `K − s N`, for every stiffness between two matrices
- Results: **no critical value in a whole range**, or one in it, from the signs of two exact
  factorisations
-/

@[expose] public section

open Matrix Module

namespace Englib

namespace ModeCount

variable {n : ℕ}

/-- **A full set of modes exists** for a symmetric `K` and a symmetric positive definite `M`. -/
theorem exists_modeBasis_posDef {K M : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = K) (hM : Mᵀ = M)
    (hp : ∀ x, x ≠ 0 → 0 < quadForm M x) : Nonempty (ModeBasis K M) := by
  -- Principal directions of `M`, from the case where the second matrix is the identity.
  have h1 : Stability.LDLCert (1 : Matrix (Fin n) (Fin n) ℝ) 1 (fun _ => 1) :=
    ⟨by simp, fun _ => one_pos, fun i j hij => Matrix.one_apply_ne hij.ne, fun i => by simp⟩
  obtain ⟨B⟩ := exists_modeBasis hM h1
  have horth : ∀ i j, B.φ i ⬝ᵥ B.φ j = if i = j then 1 else 0 := fun i j => by
    simpa using B.orth i j
  have hpos : ∀ j, 0 < B.lam j := by
    intro j
    have hne : B.φ j ≠ 0 := by
      intro h0
      have := horth j j
      simp [h0] at this
    have := hp _ hne
    rw [quadForm, B.eig j] at this
    simpa [horth] using this
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Real.sqrt (B.lam j) * B.φ j i
  have hCC : C * Cᵀ = M := by
    refine Matrix.mulVec_injective (funext fun v => ?_)
    have e1 : ∀ j, (Cᵀ *ᵥ v) j = Real.sqrt (B.lam j) * ModeShape.coef B v j := by
      intro j
      simp only [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        ModeShape.coef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.one_apply]
      ring
    conv_rhs => rw [ModeShape.expand B v]
    rw [← Matrix.mulVec_mulVec]
    funext i
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, B.eig, Matrix.one_mulVec, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    change ∑ j, C i j * (Cᵀ *ᵥ v) j = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e1]
    simp only [C, Matrix.of_apply]
    linear_combination (B.φ j i * ModeShape.coef B v j) * Real.mul_self_sqrt (hpos j).le
  have hMu : IsUnit M := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    by_contra hne
    have := hp (x - y) (sub_ne_zero.2 hne)
    rw [quadForm, Matrix.mulVec_sub] at this
    have h0 : M *ᵥ x - M *ᵥ y = 0 := sub_eq_zero.2 hxy
    rw [h0] at this
    simp at this
  have hC : IsUnit C.det := by
    have := (Matrix.isUnit_iff_isUnit_det M).1 hMu
    rw [← hCC, Matrix.det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  exact exists_modeBasis_of_factor hK hC hCC

variable {K K₁ K₂ N L : Matrix (Fin n) (Fin n) ℝ} {D : Fin n → ℝ}

/-- The quadratic form of `K − s N` on a combination of modes of the pair `(−N, K)`. -/
lemma quad_pencil (B : ModeBasis (-N) K) {s : ℝ} (hs : 0 < s) (c : Fin n → ℝ) :
    quadForm (K - s • N) (∑ i, c i • B.φ i) = s * ∑ i, c i ^ 2 * (B.lam i + 1 / s) := by
  have h := quad_modes B (-(1 / s)) c
  simp only [sub_neg_eq_add] at h
  rw [← h]
  simp only [quadForm, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_neg, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

lemma card_compl (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun i => ¬ p i).card = n := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) p
  simpa using this

/-- At most as many negative pivots of `K₂ − s N` as critical values below `s`, for `K ≤ K₂`. -/
theorem card_neg_le (B : ModeBasis (-N) K) (hle : ∀ x, quadForm K x ≤ quadForm K₂ x) {s : ℝ}
    (hs : 0 < s) (hA : LDLSigned (K₂ - s • N) L D) :
    (Finset.univ.filter (D · < 0)).card ≤
      (Finset.univ.filter fun i => B.lam i < 0 ∧ 1 / (-B.lam i) < s).card := by
  have e := finrank_add_le (K - s • N) _
    (Submodule.span ℝ (Set.range fun i :
      (Finset.univ.filter fun i => ¬ (B.lam i < 0 ∧ 1 / (-B.lam i) < s)) => B.φ i))
    (fun x hx h0 => by
      have h1 := neg_on hA hx h0
      have h2 := hle x
      rw [quadForm_sub, quadForm_smul] at h1 ⊢
      linarith)
    (fun x hx => by
      obtain ⟨c, rfl⟩ := mem_span_iff B.φ _ hx
      rw [quad_pencil B hs]
      refine mul_nonneg hs.le (Finset.sum_nonneg fun i _ => ?_)
      by_cases h : i ∈ Finset.univ.filter fun i => ¬ (B.lam i < 0 ∧ 1 / (-B.lam i) < s)
      · refine mul_nonneg (sq_nonneg _) ?_
        have h' := (Finset.mem_filter.1 h).2
        have h1s : 0 < 1 / s := one_div_pos.2 hs
        by_cases h0 : B.lam i < 0
        · have h2 : s ≤ 1 / (-B.lam i) := not_lt.1 fun h3 => h' ⟨h0, h3⟩
          rw [le_div_iff₀ (neg_pos.2 h0)] at h2
          have : -B.lam i ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
          linarith
        · linarith [not_lt.1 h0]
      · rw [ext0_out h]; simp)
  rw [finrank_piv hA.2.1 hA.2.2, finrank_modes] at e
  have := card_compl fun i => B.lam i < 0 ∧ 1 / (-B.lam i) < s
  omega

/-- At least as many negative pivots of `K₁ − s N` as critical values up to `s`, for `K₁ ≤ K`. -/
theorem le_card_neg (B : ModeBasis (-N) K) (hle : ∀ x, quadForm K₁ x ≤ quadForm K x) {s : ℝ}
    (hs : 0 < s) (hA : LDLSigned (K₁ - s • N) L D) (hD : ∀ i, D i ≠ 0) :
    (Finset.univ.filter fun i => B.lam i < 0 ∧ 1 / (-B.lam i) ≤ s).card ≤
      (Finset.univ.filter (D · < 0)).card := by
  have e := finrank_add_le (-(K₁ - s • N))
    (Submodule.span ℝ (Set.range fun i : (Finset.univ.filter (0 < D ·)) => piv L i))
    (Submodule.span ℝ (Set.range fun i :
      (Finset.univ.filter fun i => B.lam i < 0 ∧ 1 / (-B.lam i) ≤ s) => B.φ i))
    (fun x hx h0 => by
      have := pos_on hA hx h0
      simp only [quadForm, Matrix.neg_mulVec, dotProduct_neg] at this ⊢
      linarith)
    (fun x hx => by
      have h2 := hle x
      have h3 : quadForm (K - s • N) x ≤ 0 := by
        obtain ⟨c, rfl⟩ := mem_span_iff B.φ _ hx
        rw [quad_pencil B hs]
        refine mul_nonpos_of_nonneg_of_nonpos hs.le (Finset.sum_nonpos fun i _ => ?_)
        by_cases h : i ∈ Finset.univ.filter fun i => B.lam i < 0 ∧ 1 / (-B.lam i) ≤ s
        · refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
          obtain ⟨h0, h4⟩ := (Finset.mem_filter.1 h).2
          rw [div_le_iff₀ (neg_pos.2 h0)] at h4
          have : 1 / s ≤ -B.lam i := by rw [div_le_iff₀ hs]; linarith
          linarith
        · rw [ext0_out h]; simp
      have e1 : quadForm (-(K₁ - s • N)) x = -(quadForm K₁ x - s * quadForm N x) := by
        rw [← quadForm_smul, ← quadForm_sub]
        simp only [quadForm, Matrix.neg_mulVec, dotProduct_neg]
      rw [quadForm_sub, quadForm_smul] at h3
      rw [e1]
      linarith)
  rw [finrank_piv hA.2.1 hA.2.2, finrank_modes] at e
  have := card_compl (D · < 0)
  have f : Finset.univ.filter (fun i => ¬ D i < 0) = Finset.univ.filter (0 < D ·) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (Ne.symm (hD i)), le_of_lt⟩
  rw [f] at this
  omega

/-- What a critical value means for the modes: some `λᵢ < 0` with `1 / (−λᵢ) = s`. -/
lemma exists_mode_of_critical (B : ModeBasis (-N) K) (hK : Kᵀ = K) (hN : Nᵀ = N) {s : ℝ}
    (hs : 0 < s) {x : Fin n → ℝ} (hx : x ≠ 0) (he : K *ᵥ x = s • (N *ᵥ x)) :
    ∃ i, B.lam i < 0 ∧ 1 / (-B.lam i) = s := by
  by_contra hc
  push Not at hc
  have h0 : ∀ i, ModeShape.coef B x i = 0 := by
    intro i
    have h1 : B.φ i ⬝ᵥ (N *ᵥ x) = -(B.lam i * ModeShape.coef B x i) := by
      have h2 := B.eig i
      have h3 : N *ᵥ B.φ i = -(B.lam i • (K *ᵥ B.φ i)) := by
        rw [← h2, Matrix.neg_mulVec, neg_neg]
      rw [ModeShape.dot_sym hN, h3, dotProduct_neg, dotProduct_smul, smul_eq_mul,
        ModeShape.dot_sym hK]
      rfl
    have h4 : ModeShape.coef B x i = s * -(B.lam i * ModeShape.coef B x i) := by
      rw [← h1, ← smul_eq_mul, ← dotProduct_smul, ← he]
      rfl
    by_contra hne
    have h5 : 1 + s * B.lam i = 0 := by
      have : ModeShape.coef B x i * (1 + s * B.lam i) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hne
    have h6 : B.lam i < 0 := by
      by_contra h7
      nlinarith [mul_nonneg hs.le (not_lt.1 h7)]
    refine hc i h6 ?_
    rw [div_eq_iff (neg_pos.2 h6).ne']
    linarith
  refine hx ?_
  rw [ModeShape.expand B x]
  simp [h0]

/-- **No critical value in a whole range.** `K₂ − s₁ N` and `K₁ − s₂ N` have exact factorisations
with the same number of negative pivots, and those of the second are not zero. Then for every
symmetric positive definite stiffness `K` between `K₁` and `K₂` and every `s` from `s₁` to `s₂`, the
only solution of `K x = s N x` is `x = 0`. -/
theorem no_critical (hK : Kᵀ = K) (hN : Nᵀ = N) (hp : ∀ x, x ≠ 0 → 0 < quadForm K x)
    (h₁ : ∀ x, quadForm K₁ x ≤ quadForm K x) (h₂ : ∀ x, quadForm K x ≤ quadForm K₂ x)
    {s₁ s₂ : ℝ} (hs : 0 < s₁) {L₁ L₂ : Matrix (Fin n) (Fin n) ℝ} {D₁ D₂ : Fin n → ℝ}
    (hA₁ : LDLSigned (K₂ - s₁ • N) L₁ D₁) (hA₂ : LDLSigned (K₁ - s₂ • N) L₂ D₂)
    (hD₂ : ∀ i, D₂ i ≠ 0)
    (hc : (Finset.univ.filter (D₂ · < 0)).card ≤ (Finset.univ.filter (D₁ · < 0)).card)
    {s : ℝ} (hs₁ : s₁ ≤ s) (hs₂ : s ≤ s₂) {x : Fin n → ℝ} (he : K *ᵥ x = s • (N *ᵥ x)) :
    x = 0 := by
  by_contra hx
  obtain ⟨B⟩ := exists_modeBasis_posDef (K := -N) (M := K)
    (by rw [Matrix.transpose_neg, hN]) hK hp
  obtain ⟨i, hi, hi'⟩ := exists_mode_of_critical B hK hN (hs.trans_le hs₁) hx he
  have a := card_neg_le B h₂ hs hA₁
  have b := le_card_neg B h₁ (hs.trans_le (hs₁.trans hs₂)) hA₂ hD₂
  have sub : (Finset.univ.filter fun i => B.lam i < 0 ∧ 1 / (-B.lam i) < s₁) ⊂
      Finset.univ.filter fun i => B.lam i < 0 ∧ 1 / (-B.lam i) ≤ s₂ := by
    refine (Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1, hj.2.le.trans (hs₁.trans hs₂)⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi, hi'.le.trans hs₂⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
      exact fun _ => hs₁.trans hi'.ge
  have := Finset.card_lt_card sub
  omega

/-- **No critical value up to `s₂`**: `K₁ − s₂ N` has only positive pivots. -/
theorem no_critical_upTo (hK : Kᵀ = K) (hN : Nᵀ = N) (hp : ∀ x, x ≠ 0 → 0 < quadForm K x)
    (h₁ : ∀ x, quadForm K₁ x ≤ quadForm K x) {s₂ : ℝ}
    (hA₂ : LDLSigned (K₁ - s₂ • N) L D) (hD : ∀ i, D i ≠ 0)
    (hc : (Finset.univ.filter (D · < 0)).card = 0)
    {s : ℝ} (hs₁ : 0 ≤ s) (hs₂ : s ≤ s₂) {x : Fin n → ℝ} (he : K *ᵥ x = s • (N *ᵥ x)) :
    x = 0 := by
  by_contra hx
  rcases hs₁.eq_or_lt with h0 | h0
  · have := hp x hx
    rw [quadForm, he, ← h0] at this
    simp at this
  obtain ⟨B⟩ := exists_modeBasis_posDef (K := -N) (M := K)
    (by rw [Matrix.transpose_neg, hN]) hK hp
  obtain ⟨i, hi, hi'⟩ := exists_mode_of_critical B hK hN h0 hx he
  have b := le_card_neg B h₁ (h0.trans_le hs₂) hA₂ hD
  rw [hc, Nat.le_zero, Finset.card_eq_zero] at b
  have : i ∈ Finset.univ.filter fun i => B.lam i < 0 ∧ 1 / (-B.lam i) ≤ s₂ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi, hi'.le.trans hs₂⟩
  rw [b] at this
  simp at this

/-- **A critical value in a range.** `K₂ − s₂ N` has more negative pivots than `K₁ − s₁ N` (none of
these zero). Then for every symmetric positive definite stiffness `K` between `K₁` and `K₂`, some
`s` strictly between `s₁` and `s₂` is critical. -/
theorem exists_critical (hK : Kᵀ = K) (hN : Nᵀ = N) (hp : ∀ x, x ≠ 0 → 0 < quadForm K x)
    (h₁ : ∀ x, quadForm K₁ x ≤ quadForm K x) (h₂ : ∀ x, quadForm K x ≤ quadForm K₂ x)
    {s₁ s₂ : ℝ} (hs : 0 < s₁) (hs₂ : 0 < s₂) {L₁ L₂ : Matrix (Fin n) (Fin n) ℝ}
    {D₁ D₂ : Fin n → ℝ} (hA₁ : LDLSigned (K₁ - s₁ • N) L₁ D₁) (hD₁ : ∀ i, D₁ i ≠ 0)
    (hA₂ : LDLSigned (K₂ - s₂ • N) L₂ D₂)
    (hc : (Finset.univ.filter (D₁ · < 0)).card < (Finset.univ.filter (D₂ · < 0)).card) :
    ∃ s, s₁ < s ∧ s < s₂ ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧ K *ᵥ x = s • (N *ᵥ x) := by
  obtain ⟨B⟩ := exists_modeBasis_posDef (K := -N) (M := K)
    (by rw [Matrix.transpose_neg, hN]) hK hp
  have a := le_card_neg B h₁ hs hA₁ hD₁
  have b := card_neg_le B h₂ hs₂ hA₂
  obtain ⟨i, hi, hi'⟩ : ∃ i ∈ Finset.univ.filter (fun i => B.lam i < 0 ∧ 1 / (-B.lam i) < s₂),
      i ∉ Finset.univ.filter fun i => B.lam i < 0 ∧ 1 / (-B.lam i) ≤ s₁ := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (fun i hi => hcon i hi)
    omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hi hi'
  have hne : B.φ i ≠ 0 := by
    intro h0
    have := B.orth i i
    simp [h0] at this
  refine ⟨1 / (-B.lam i), hi' hi.1, hi.2, B.φ i, hne, ?_⟩
  have h := B.eig i
  have h3 : N *ᵥ B.φ i = (-B.lam i) • (K *ᵥ B.φ i) := by
    rw [neg_smul, ← h, Matrix.neg_mulVec, neg_neg]
  rw [h3, smul_smul, one_div, inv_mul_cancel₀ (neg_pos.2 hi.1).ne', one_smul]

end ModeCount

end Englib
