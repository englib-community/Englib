/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Modes.Count
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# How close a computed mode shape is to the true one

A program gives a mode shape `v` and a value `μ` (for example `vᵀKv / vᵀMv`). Write `v` in the
true modes: `v = Σ cᵢ φᵢ`, with `cᵢ = φᵢᵀ M v`. The leftover force `r = K v − μ M v` measures how
far `v` is from a true mode: if `M w = r`, then `wᵀ M w = Σ (λᵢ − μ)² cᵢ²`.

So if every mode outside a window `[a, b)` of values `λ` is at least `γ` away from `μ`, the part
of `v` made of those modes is small: `γ² Σ_{outside} cᵢ² ≤ wᵀ M w`. When the window holds a single
mode (which counting proves, `ModeCount.card_below`), this bounds the angle between `v` and that
mode, measured with the mass matrix. In vibration testing this is the "modal assurance criterion"
(MAC) between `v` and the true mode: `MAC = c² / (vᵀ M v)` for the single mode in the window.

## Main statements

* `ModeShape.sum_coef_sq`: `Σ cᵢ² = vᵀ M v`.
* `ModeShape.outside_le`: **`γ² Σ_{outside} cᵢ² ≤ wᵀ M w`**.
* `ModeShape.card_window`: the number of modes in `[a, b)` from the counts below `a` and `b`.

Here `K` and `M` are symmetric. Nothing is assumed about how `v` was computed.
-/

@[expose] public section

open Matrix

namespace Englib

namespace ModeShape

open ModeCount

variable {n : ℕ} {K M : Matrix (Fin n) (Fin n) ℝ}

/-- The part of `v` along mode `i`: `cᵢ = φᵢᵀ M v`. -/
noncomputable def coef (B : ModeBasis K M) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  B.φ i ⬝ᵥ (M *ᵥ v)

lemma linearIndependent_φ (B : ModeBasis K M) : LinearIndependent ℝ B.φ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun x => B.φ j ⬝ᵥ (M *ᵥ x)) hc
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, B.orth,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.mulVec_zero, dotProduct_zero] at this
  simpa using this

/-- **Every vector is a sum of modes**: `v = Σ cᵢ φᵢ`. -/
lemma expand (B : ModeBasis K M) (v : Fin n → ℝ) : v = ∑ i, coef B v i • B.φ i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : Fintype.card (Fin n) = Module.finrank ℝ (Fin n → ℝ) := by simp
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_φ B) hc
  have hb : ∀ i, b i = B.φ i := fun i => by simp [b]
  have hv := b.sum_repr v
  simp only [hb] at hv
  have hd : ∀ j, coef B v j = b.repr v j := by
    intro j
    conv_lhs => rw [coef, ← hv]
    simp [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, B.orth]
  conv_lhs => rw [← hv]
  simp only [hd]

/-- The mass-weighted square of a sum of modes is the sum of the squares. -/
lemma quad_sum (B : ModeBasis K M) (c : Fin n → ℝ) :
    (∑ i, c i • B.φ i) ⬝ᵥ (M *ᵥ ∑ i, c i • B.φ i) = ∑ i, c i ^ 2 := by
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, sum_dotProduct,
    dotProduct_smul, smul_dotProduct, B.orth, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **`Σ cᵢ² = vᵀ M v`.** -/
lemma sum_coef_sq (B : ModeBasis K M) (v : Fin n → ℝ) :
    ∑ i, coef B v i ^ 2 = v ⬝ᵥ (M *ᵥ v) := by
  conv_rhs => rw [expand B v]
  exact (quad_sum B _).symm

lemma dot_sym {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (x y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]

/-- If `M w = K v − μ M v`, the parts of `w` are `(λᵢ − μ) cᵢ`. -/
lemma coef_w (B : ModeBasis K M) (hK : Kᵀ = K) (hM : Mᵀ = M) {v w : Fin n → ℝ} {μ : ℝ}
    (hw : M *ᵥ w = K *ᵥ v - μ • (M *ᵥ v)) (i : Fin n) :
    coef B w i = (B.lam i - μ) * coef B v i := by
  simp only [coef, hw, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [dot_sym hK, B.eig, dotProduct_smul, smul_eq_mul, dot_sym hM]
  ring

/-- **`γ² Σ_{outside} cᵢ² ≤ wᵀ M w`**: the part of `v` made of modes with `λ` outside `[a, b)`
is small when `μ` is at least `γ` inside the window and the leftover `w` is small. -/
theorem outside_le (B : ModeBasis K M) (hK : Kᵀ = K) (hM : Mᵀ = M) {v w : Fin n → ℝ} {μ : ℝ}
    (hw : M *ᵥ w = K *ᵥ v - μ • (M *ᵥ v)) {a b γ : ℝ} (hγ : 0 ≤ γ) (ha : a + γ ≤ μ)
    (hb : μ + γ ≤ b) :
    γ ^ 2 * ∑ i ∈ Finset.univ.filter (fun i => ¬(a ≤ B.lam i ∧ B.lam i < b)), coef B v i ^ 2 ≤
      w ⬝ᵥ (M *ᵥ w) := by
  rw [← sum_coef_sq B w, Finset.mul_sum]
  simp only [coef_w B hK hM hw, mul_pow]
  calc ∑ i ∈ Finset.univ.filter (fun i => ¬(a ≤ B.lam i ∧ B.lam i < b)), γ ^ 2 * coef B v i ^ 2
      ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬(a ≤ B.lam i ∧ B.lam i < b)),
          (B.lam i - μ) ^ 2 * coef B v i ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le,
          not_lt] at hi
        have : γ ^ 2 ≤ (B.lam i - μ) ^ 2 := by
          rcases hi with h | h <;> nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ ≤ ∑ i, (B.lam i - μ) ^ 2 * coef B v i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => by positivity

/-- The number of modes with `λ` in `[a, b)` is the number below `b` minus the number below `a`. -/
lemma card_window (B : ModeBasis K M) {a b : ℝ} (hab : a ≤ b) :
    (Finset.univ.filter fun i => a ≤ B.lam i ∧ B.lam i < b).card +
      (Finset.univ.filter fun i => B.lam i < a).card =
      (Finset.univ.filter fun i => B.lam i < b).card := by
  have e1 : ((Finset.univ.filter fun i => B.lam i < b).filter fun i => B.lam i < a) =
      Finset.univ.filter fun i => B.lam i < a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.trans_le hab, h⟩⟩
  have e2 : ((Finset.univ.filter fun i => B.lam i < b).filter fun i => ¬B.lam i < a) =
      Finset.univ.filter fun i => a ≤ B.lam i ∧ B.lam i < b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i => B.lam i < b)
    (p := fun i => B.lam i < a), e1, e2, add_comm]

end ModeShape

end Englib
