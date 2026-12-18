/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Modes.Buckling
public import Englib.Cert.Core.Modes.Frequencies.Meaning

/-!
# Certificates on higher buckling factors: what they mean

The theorems about verified buckling claims (`Englib.Cert.Core.Modes.Buckling`) that need
Mathlib. The checker's matrices are Mathlib's (`MatQ.asMat`) and its counts of negative pivots are
the model's (`Cert.negCount_spec`), so the theorems of `Englib.Core.Modes.Count` and
`Englib.Core.Modes.Shape` hold for them.

## Main statements

* `Cert.win_shape`: a computed shape is close to the true one, for any pair and window.
* `Cert.VerifiedBucklingModes.exists_shapes`: a full set of buckling shapes exists.
* `Cert.VerifiedBucklingModes.counts`: **buckling factor number `k` lies in `[lo, hi)`**.
* `Cert.VerifiedBucklingModes.shape`: **a computed buckled shape is close to the true one**.
-/

@[expose] public section

namespace Englib.Cert

open Englib.Run Englib.Cert Matrix

/-- **A computed shape is close to the true one** (any pair `(K, M)`, any window `[a, b)` of
`λ`). If `winShapeOk` holds, then in every full set of modes exactly one has `λ` in `[a, b)`,
exactly `k − 1` lie below `a`, and the MAC between `v` and that mode is at least `mac`:
`mac · vᵀMv ≤ (φᵀ M v)²`, with `φ` scaled so that `φᵀ M φ = 1`. -/
theorem win_shape {n : ℕ} {K M : Fin n → Fin n → ℚ} (hK : (MatQ.asMat K)ᵀ = MatQ.asMat K)
    (hM : (MatQ.asMat M)ᵀ = MatQ.asMat M) {Kr Mr : Matrix (Fin n) (Fin n) ℝ}
    (eK : Kr = (MatQ.asMat K).map (Rat.castHom ℝ)) (eM : Mr = (MatQ.asMat M).map (Rat.castHom ℝ))
    (B : ModeCount.ModeBasis Kr Mr) {k : ℕ} {a b mac : ℚ}
    {v : Fin n → ℚ} (h : winShapeOk K M k a b v mac = true) :
    ∃ i, ((a : ℝ) ≤ B.lam i ∧ B.lam i < b) ∧
      (∀ j, ((a : ℝ) ≤ B.lam j ∧ B.lam j < b) → j = i) ∧
      (Finset.univ.filter fun j => B.lam j < (a : ℝ)).card = k - 1 ∧
      (mac : ℝ) * ((fun j => (v j : ℝ)) ⬝ᵥ (Mr *ᵥ fun j => (v j : ℝ))) ≤
        ModeShape.coef B (fun j => (v j : ℝ)) i ^ 2 := by
  subst eK eM
  simp only [winShapeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hk⟩, hq⟩, hγ⟩, -⟩, hw⟩, hρ⟩ := h
  have hw' : MatQ.asMat M *ᵥ shW K M v =
      MatQ.asMat K *ᵥ v - shMu K M v • (MatQ.asMat M *ᵥ v) := by
    funext i
    have := hw i
    simp only [MatQ.mulVec_eq, shRhs] at this
    simpa using this
  simp only [MatQ.dot_eq, MatQ.mulVec_eq] at hρ
  have ca := card_below_of B ha
  have cb := card_below_of B hb
  have g1 := min_le_left (shMu K M v - a) (b - shMu K M v)
  have g2 := min_le_right (shMu K M v - a) (b - shMu K M v)
  rw [← winGamma] at g1 g2
  have hab : (a : ℝ) ≤ b := by exact_mod_cast (by linarith : a ≤ b)
  have cw := ModeShape.card_window B hab
  rw [ca, cb] at cw
  have c1 : (Finset.univ.filter fun i => (a : ℝ) ≤ B.lam i ∧ B.lam i < b).card = 1 := by
    omega
  obtain ⟨i, hI⟩ := Finset.card_eq_one.1 c1
  have memi : ∀ j, ((a : ℝ) ≤ B.lam j ∧ B.lam j < b) ↔ j = i := by
    intro j
    have := congrArg (j ∈ ·) hI
    simpa using this
  refine ⟨i, (memi i).2 rfl, fun j hj => (memi j).1 hj, ca, ?_⟩
  have hKr : ((MatQ.asMat K).map (Rat.castHom ℝ))ᵀ = (MatQ.asMat K).map (Rat.castHom ℝ) := by
    rw [← Matrix.transpose_map, hK]
  have hMr : ((MatQ.asMat M).map (Rat.castHom ℝ))ᵀ = (MatQ.asMat M).map (Rat.castHom ℝ) := by
    rw [← Matrix.transpose_map, hM]
  have hwr : (MatQ.asMat M).map (Rat.castHom ℝ) *ᵥ (fun j => (shW K M v j : ℝ)) =
      (MatQ.asMat K).map (Rat.castHom ℝ) *ᵥ (fun j => (v j : ℝ)) -
        (shMu K M v : ℝ) • ((MatQ.asMat M).map (Rat.castHom ℝ) *ᵥ fun j => (v j : ℝ)) := by
    rw [← cast_mulVec, ← cast_mulVec, ← cast_mulVec, hw']
    ext j; simp
  have hγr : (0 : ℝ) ≤ winGamma K M a b v := by exact_mod_cast hγ.le
  have hout := ModeShape.outside_le B hKr hMr hwr (a := a) (b := b) hγr
    (by exact_mod_cast (by linarith : a + winGamma K M a b v ≤ shMu K M v))
    (by exact_mod_cast (by linarith : shMu K M v + winGamma K M a b v ≤ b))
  have hρr : (fun j => (shW K M v j : ℝ)) ⬝ᵥ
      ((MatQ.asMat M).map (Rat.castHom ℝ) *ᵥ fun j => (shW K M v j : ℝ)) ≤
      (1 - (mac : ℝ)) * (winGamma K M a b v : ℝ) ^ 2 * (shQ M v : ℝ) := by
    rw [← cast_mulVec, ← cast_dot]
    exact_mod_cast hρ
  have hqr : ((shQ M v : ℚ) : ℝ) =
      (fun j => (v j : ℝ)) ⬝ᵥ ((MatQ.asMat M).map (Rat.castHom ℝ) *ᵥ fun j => (v j : ℝ)) := by
    rw [← cast_mulVec, ← cast_dot, shQ, MatQ.dot_eq, MatQ.mulVec_eq]
  have hsum := ModeShape.sum_coef_sq B (fun j => (v j : ℝ))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => (a : ℝ) ≤ B.lam j ∧ B.lam j < b), hI, Finset.sum_singleton] at hsum
  have hγpos : (0 : ℝ) < winGamma K M a b v := by exact_mod_cast hγ
  rw [← hqr] at hsum ⊢
  have key : (winGamma K M a b v : ℝ) ^ 2 *
      ((shQ M v : ℝ) - ModeShape.coef B (fun j => (v j : ℝ)) i ^ 2) ≤
      (winGamma K M a b v : ℝ) ^ 2 * ((1 - (mac : ℝ)) * (shQ M v : ℝ)) := by
    nlinarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith

/-- For `s > 0`: `λ < −1/s` exactly when shape `λ` buckles (`λ < 0`) at a factor `1/(−λ)` below
`s`. -/
theorem lt_neg_inv_iff {lam s : ℝ} (hs : 0 < s) : lam < -1 / s ↔ lam < 0 ∧ 1 / (-lam) < s := by
  constructor
  · intro h
    have h0 : lam < 0 := h.trans (div_neg_of_neg_of_pos (by norm_num) hs)
    refine ⟨h0, ?_⟩
    rw [div_lt_iff₀ (neg_pos.2 h0)]
    have : 1 / s < -lam := by rw [neg_div] at h; linarith
    rw [div_lt_iff₀ hs] at this
    linarith
  · rintro ⟨h0, h1⟩
    rw [div_lt_iff₀ (neg_pos.2 h0)] at h1
    have : 1 / s < -lam := by rw [div_lt_iff₀ hs]; linarith
    rw [neg_div]
    linarith

/-- `KG` is symmetric, in Mathlib's words. -/
theorem VerifiedBucklingModes.hB' (V : VerifiedBucklingModes) :
    (MatQ.asMat V.B)ᵀ = MatQ.asMat V.B := by
  have h := MatQ.same_iff.1 V.hB
  rw [MatQ.transpose_eq] at h
  exact h

/-- `K` is symmetric, in Mathlib's words. -/
theorem VerifiedBucklingModes.hKs' (V : VerifiedBucklingModes) :
    (MatQ.asMat V.K)ᵀ = MatQ.asMat V.K := by
  have h := MatQ.same_iff.1 V.hKs
  rw [MatQ.transpose_eq] at h
  exact h

/-- The stiffness matrix with real entries. -/
noncomputable def VerifiedBucklingModes.Kr (V : VerifiedBucklingModes) :
    Matrix (Fin V.n) (Fin V.n) ℝ := (MatQ.asMat V.K).map (Rat.castHom ℝ)

/-- The geometric stiffness with real entries. -/
noncomputable def VerifiedBucklingModes.Br (V : VerifiedBucklingModes) :
    Matrix (Fin V.n) (Fin V.n) ℝ := (MatQ.asMat V.B).map (Rat.castHom ℝ)

/-- **A full set of buckling shapes exists**: `−KG φᵢ = λᵢ K φᵢ` for `n` shapes; shape `i`
buckles at the load factor `1 / (−λᵢ)` when `λᵢ < 0` (`ModeCount.card_buckle`). -/
theorem VerifiedBucklingModes.exists_shapes (V : VerifiedBucklingModes) :
    Nonempty (ModeCount.ModeBasis (-V.Br) V.Kr) := by
  have hK := V.hK
  simp only [ldlOk, decide_eq_true_eq, Stability.ldlCertQ_iff] at hK
  refine ModeCount.exists_modeBasis ?_ (Modes.LDLCert.cast hK)
  rw [VerifiedBucklingModes.Br, Matrix.transpose_neg, ← Matrix.transpose_map, V.hB']

/-- The number of shapes that buckle below `s > 0` is the count of negative pivots. -/
theorem card_buckle_of {n : ℕ} {K B : Fin n → Fin n → ℚ}
    (S : ModeCount.ModeBasis (-(MatQ.asMat B).map (Rat.castHom ℝ))
      ((MatQ.asMat K).map (Rat.castHom ℝ))) {s : ℚ}
    (hs : 0 < s) {c : ℕ} (h : negCount (shiftMat K B s) = some c) :
    (Finset.univ.filter fun i => S.lam i < 0 ∧ 1 / (-S.lam i) < (s : ℝ)).card = c := by
  obtain ⟨L, D, hA, hD, hc⟩ := negCount_spec h
  rw [shiftMat_eq, map_shift] at hA
  rw [ModeCount.card_buckle S (by exact_mod_cast hs) hA hD, hc]

/-- **Buckling factor number `k` lies in `[lo, hi)`**: in every full set of buckling shapes, at
most `k − 1` buckle at a load factor below `lo`, and at least `k` below `hi`. -/
theorem VerifiedBucklingModes.counts (V : VerifiedBucklingModes)
    (S : ModeCount.ModeBasis (-V.Br) V.Kr) {k : ℕ} {lo hi : ℚ} (hc : (k, lo, hi) ∈ V.claims) :
    (Finset.univ.filter fun i => S.lam i < 0 ∧ 1 / (-S.lam i) < (lo : ℝ)).card + 1 ≤ k ∧
      k ≤ (Finset.univ.filter fun i => S.lam i < 0 ∧ 1 / (-S.lam i) < (hi : ℝ)).card := by
  have h := V.hC _ hc
  simp only [buckleOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, -, hlo, hlohi⟩, h1⟩, h2⟩ := h
  constructor
  · revert h1
    split
    · next c hc1 =>
      intro h1
      rw [card_buckle_of S hlo hc1]
      simpa using h1
    · intro h1; simp at h1
  · revert h2
    split
    · next c hc2 =>
      intro h2
      rw [card_buckle_of S (hlo.trans hlohi) hc2]
      simpa using h2
    · intro h2; simp at h2

/-- **A computed buckled shape is close to the true one.** For a shape claim
`(k, lo, hi, v, mac)` and every full set of buckling shapes (`−KG φᵢ = λᵢ K φᵢ`), exactly one
shape buckles at a factor `1/(−λᵢ)` in `[lo, hi)`, exactly `k − 1` buckle below `lo`, and the MAC
between `v` and that shape is at least `mac`. The MAC here weighs by the stiffness `K`:
`mac · vᵀKv ≤ (φᵀ K v)²`, with `φᵀ K φ = 1`. -/
theorem VerifiedBucklingModes.shape (V : VerifiedBucklingModes)
    (S : ModeCount.ModeBasis (-V.Br) V.Kr) {k : ℕ} {lo hi mac : ℚ} {v : Fin V.n → ℚ}
    (hs : (k, lo, hi, v, mac) ∈ V.shapes) :
    ∃ i, (S.lam i < 0 ∧ (lo : ℝ) ≤ 1 / (-S.lam i) ∧ 1 / (-S.lam i) < hi) ∧
      (∀ j, (S.lam j < 0 ∧ (lo : ℝ) ≤ 1 / (-S.lam j) ∧ 1 / (-S.lam j) < hi) → j = i) ∧
      (Finset.univ.filter fun j => S.lam j < 0 ∧ 1 / (-S.lam j) < (lo : ℝ)).card = k - 1 ∧
      (mac : ℝ) * ((fun j => (v j : ℝ)) ⬝ᵥ (V.Kr *ᵥ fun j => (v j : ℝ))) ≤
        ModeShape.coef S (fun j => (v j : ℝ)) i ^ 2 := by
  have h := V.hS _ hs
  simp only [bShapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hlohi⟩, h⟩ := h
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast hlo.trans hlohi
  have hBs : (MatQ.asMat (MatQ.neg V.B))ᵀ = MatQ.asMat (MatQ.neg V.B) := by
    rw [MatQ.neg_eq, Matrix.transpose_neg, V.hB']
  obtain ⟨i, hwin, huniq, hcount, hmac⟩ := win_shape hBs V.hKs'
    (by rw [MatQ.neg_eq]; ext a b; simp [VerifiedBucklingModes.Br]) rfl S h
  -- The window `[−1/lo, −1/hi)` of `λ` is the window `[lo, hi)` of buckling factors.
  have win : ∀ j, ((((-1 / lo : ℚ)) : ℝ) ≤ S.lam j ∧ S.lam j < ((-1 / hi : ℚ) : ℝ)) ↔
      (S.lam j < 0 ∧ (lo : ℝ) ≤ 1 / (-S.lam j) ∧ 1 / (-S.lam j) < hi) := by
    intro j
    push_cast
    rw [lt_neg_inv_iff hhiR, ← not_lt, lt_neg_inv_iff hloR]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, not_lt.1 fun h => h1 ⟨h2, h⟩, h3⟩
    · rintro ⟨h2, h1, h3⟩
      exact ⟨fun h => absurd h.2 (not_lt.2 h1), h2, h3⟩
  refine ⟨i, (win i).1 hwin, fun j hj => huniq j ((win j).2 hj), ?_, hmac⟩
  rw [← hcount]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  push_cast
  exact (lt_neg_inv_iff hloR).symm

end Englib.Cert
