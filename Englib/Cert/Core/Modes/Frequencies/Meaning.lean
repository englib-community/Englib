/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Modes.Frequencies
public import Englib.Cert.Core.Modes.Meaning
public import Englib.Core.Modes.Basis
public import Englib.Core.Modes.Shape

/-!
# Certificates of natural frequencies: what they mean

The theorems about verified `mode-frequencies` certificates (`Englib.Cert.Core.Modes.Frequencies`)
that need Mathlib. The checker's matrices are Mathlib's (`MatQ.asMat`) and its counts of negative
pivots are those of the model (`Cert.negCount_spec`), so the theorems of `Englib.Core.Modes.Count`
and `Englib.Core.Modes.Shape` hold for them.

## Main statements

* `Cert.VerifiedModeFrequencies.exists_modes`: a full set of modes exists.
* `Cert.VerifiedModeFrequencies.counts`: **in every full set of modes, at most `mode − 1`
  frequencies are below `lo` and at least `mode` below `hi`**.
* `Cert.VerifiedModeFrequencies.shape`: **a computed mode shape is close to the true one**.
-/

@[expose] public section

namespace Englib.Cert

open Englib.Run Englib.Cert Matrix

/-- What `signedOk` checks, in Mathlib's words. -/
theorem signedOk_spec {n : ℕ} {A L : Fin n → Fin n → ℚ} {D : Fin n → ℚ}
    (h : signedOk A L D = true) :
    MatQ.asMat A = MatQ.asMat L * diagonal D * (MatQ.asMat L)ᵀ ∧ (∀ i j, i < j → L i j = 0) ∧
      (∀ i, L i i = 1) ∧ ∀ i, D i ≠ 0 := by
  simp only [signedOk, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  refine ⟨?_, fun i j hij => ?_, fun i => ?_, fun i => (h i i).2⟩
  · have e : A = MatQ.ldl L D := funext fun i => funext fun j => (h i j).1.1.1
    rw [MatQ.ldl_eq] at e
    exact e
  · exact ((h i j).1.1.2).resolve_left (not_not.2 hij)
  · exact ((h i i).1.2).resolve_left (not_not.2 rfl)

/-- The number of elements of `Fin n` with `p` is the count of the list `0, …, n − 1`. -/
theorem card_filter_eq_countP {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (List.finRange n).countP fun i => decide (p i) := by
  have h : Finset.univ.filter p = ((List.finRange n).filter fun i => decide (p i)).toFinset := by
    ext i
    simp
  rw [h, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.countP_eq_length_filter]

/-- What `negCount` gives, over the reals. -/
theorem negCount_spec {n : ℕ} {A : Fin n → Fin n → ℚ} {m : ℕ} (h : negCount A = some m) :
    ∃ (L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ),
      ModeCount.LDLSigned ((MatQ.asMat A).map (Rat.castHom ℝ)) L D ∧ (∀ i, D i ≠ 0) ∧
        (Finset.univ.filter (D · < 0)).card = m := by
  simp only [negCount] at h
  split_ifs at h with hc
  obtain ⟨he, hL, h1, hD⟩ := signedOk_spec hc
  refine ⟨(MatQ.asMat (ldlOf A).1).map (Rat.castHom ℝ), fun i => ((ldlOf A).2 i : ℝ),
    ⟨?_, fun i j hij => ?_, fun i => ?_⟩, fun i => by simpa using hD i, ?_⟩
  · conv_lhs => rw [he]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.diagonal_map (map_zero _)]
    rfl
  · simp [hL i j hij]
  · simp [h1 i]
  · rw [← Option.some_inj.1 h, card_filter_eq_countP]
    simp

/-- The stiffness matrix with real entries. -/
noncomputable def VerifiedModeFrequencies.Kr (V : VerifiedModeFrequencies) :
    Matrix (Fin V.n) (Fin V.n) ℝ := (MatQ.asMat V.K).map (Rat.castHom ℝ)

/-- The mass matrix with real entries. -/
noncomputable def VerifiedModeFrequencies.Mr (V : VerifiedModeFrequencies) :
    Matrix (Fin V.n) (Fin V.n) ℝ := (MatQ.asMat V.M).map (Rat.castHom ℝ)

/-- `K` is symmetric, in Mathlib's words. -/
theorem VerifiedModeFrequencies.hK' (V : VerifiedModeFrequencies) :
    (MatQ.asMat V.K)ᵀ = MatQ.asMat V.K := by
  have h := MatQ.same_iff.1 V.hK
  rw [MatQ.transpose_eq] at h
  exact h

/-- `M` is symmetric, in Mathlib's words. -/
theorem VerifiedModeFrequencies.hMs' (V : VerifiedModeFrequencies) :
    (MatQ.asMat V.M)ᵀ = MatQ.asMat V.M := by
  have h := MatQ.same_iff.1 V.hMs
  rw [MatQ.transpose_eq] at h
  exact h

/-- **A full set of modes exists.** -/
theorem VerifiedModeFrequencies.exists_modes (V : VerifiedModeFrequencies) :
    Nonempty (ModeCount.ModeBasis V.Kr V.Mr) := by
  have hM := V.hM
  simp only [ldlOk, decide_eq_true_eq, Stability.ldlCertQ_iff] at hM
  refine ModeCount.exists_modeBasis ?_ (Modes.LDLCert.cast hM)
  rw [VerifiedModeFrequencies.Kr, ← Matrix.transpose_map, V.hK']

/-- The number of modes with `λ < σ` is the count of negative pivots. -/
theorem card_below_of {n : ℕ} {K M : Fin n → Fin n → ℚ}
    (B : ModeCount.ModeBasis ((MatQ.asMat K).map (Rat.castHom ℝ))
      ((MatQ.asMat M).map (Rat.castHom ℝ))) {σ : ℚ} {c : ℕ}
    (h : negCount (shiftMat K M σ) = some c) :
    (Finset.univ.filter (B.lam · < σ)).card = c := by
  obtain ⟨L, D, hA, hD, hc⟩ := negCount_spec h
  rw [shiftMat_eq, map_shift] at hA
  rw [ModeCount.card_below B hA hD, hc]

/-- A mode with frequency below `lo` has `λ < (2 piHi lo)²`. -/
theorem lam_lt_of_freq_lt {lam lo : ℝ} (hlo : 0 ≤ lo) (h : Modes.freq lam < lo) :
    lam < (2 * Modes.piHi * lo) ^ 2 := by
  rcases lt_or_ge lam 0 with h0 | h0
  · exact h0.trans_le (sq_nonneg _)
  · rw [Modes.lam_eq lam h0]
    have hf : 0 ≤ Modes.freq lam := by simp only [Modes.freq]; positivity
    have : 2 * Real.pi * Modes.freq lam < 2 * Modes.piHi * lo := by
      have := Modes.lt_piHi
      nlinarith [Real.pi_pos]
    exact pow_lt_pow_left₀ this (by positivity) two_ne_zero

/-- A mode with `λ < (2 piLo hi)²` has frequency below `hi`. -/
theorem freq_lt_of_lam_lt {lam hi : ℝ} (hhi : 0 < hi) (h : lam < (2 * Modes.piLo * hi) ^ 2) :
    Modes.freq lam < hi := by
  rcases lt_or_ge lam 0 with h0 | h0
  · simp only [Modes.freq, Real.sqrt_eq_zero'.2 h0.le, zero_div]; exact hhi
  · rw [Modes.lam_eq lam h0] at h
    have hf : 0 ≤ Modes.freq lam := by simp only [Modes.freq]; positivity
    have hp : (0 : ℝ) < Modes.piLo := by
      have := Modes.piLo_lt; simp only [Modes.piLo]; norm_num
    have := (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h
    have := Modes.piLo_lt
    nlinarith [Real.pi_pos]

/-- **In every full set of modes, at most `mode − 1` frequencies are below `lo` and at least
`mode` are below `hi`**: frequency number `mode` (counted from the lowest, with repeats) lies in
`[lo, hi)`. -/
theorem VerifiedModeFrequencies.counts (V : VerifiedModeFrequencies)
    (B : ModeCount.ModeBasis V.Kr V.Mr) {k : ℕ} {lo hi : ℚ} (hc : (k, lo, hi) ∈ V.claims) :
    (Finset.univ.filter fun i => Modes.freq (B.lam i) < lo).card + 1 ≤ k ∧
      k ≤ (Finset.univ.filter fun i => Modes.freq (B.lam i) < hi).card := by
  have h := V.hC _ hc
  simp only [claimOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, -, hlo, hlohi⟩, h1⟩, h2⟩ := h
  have hhi : (0 : ℝ) < hi := by exact_mod_cast hlo.trans_lt hlohi
  constructor
  · revert h1
    split
    · next c hc1 =>
      intro h1
      have e := card_below_of B hc1
      have sub : (Finset.univ.filter fun i => Modes.freq (B.lam i) < lo) ⊆
          Finset.univ.filter (B.lam · < ((lamLo lo : ℚ) : ℝ)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have := lam_lt_of_freq_lt (by exact_mod_cast hlo) hi
        simpa [lamLo] using this
      have := Finset.card_le_card sub
      simp only [decide_eq_true_eq] at h1
      omega
    · intro h1; simp at h1
  · revert h2
    split
    · next c hc2 =>
      intro h2
      have e := card_below_of B hc2
      have sub : Finset.univ.filter (B.lam · < ((lamHi hi : ℚ) : ℝ)) ⊆
          (Finset.univ.filter fun i => Modes.freq (B.lam i) < hi) := by
        intro i hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        exact freq_lt_of_lam_lt hhi (by simpa [lamHi] using hi')
      have := Finset.card_le_card sub
      simp only [decide_eq_true_eq] at h2
      omega
    · intro h2; simp at h2

/-- **No mode is unstable**, but for a growth slower than `slowGrowth` (hertz, for `√−λ / 2π`):
the frequencies counted are those of vibrations, not the made-up value `√λ = 0` that a negative `λ`
has in Lean. -/
theorem VerifiedModeFrequencies.steady (V : VerifiedModeFrequencies)
    (B : ModeCount.ModeBasis V.Kr V.Mr) (i : Fin V.n) :
    -(2 * (Modes.piHi : ℝ) * slowGrowth) ^ 2 < B.lam i := by
  by_cases h1 : (V.claims.any fun c => c.1 == 1) = false
  · refine lam_gt_of_steadyOk V.hM (V.hSteady h1) (φ := B.φ i) (fun h => ?_) (B.eig i)
    simpa [h] using B.orth i i
  · obtain ⟨⟨k, lo, hi⟩, hc, hk⟩ := List.any_eq_true.1 (Bool.not_eq_false _ ▸ h1)
    have hk : k = 1 := by simpa using hk
    subst hk
    have h := V.hC _ hc
    simp only [claimOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h1⟩, -⟩ := h
    revert h1
    split
    · next c hc1 =>
      intro h1
      have e := card_below_of B hc1
      simp only [decide_eq_true_eq] at h1
      have h0 : (Finset.univ.filter (B.lam · < ((lamLo lo : ℚ) : ℝ))).card = 0 := by omega
      have hi := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0) (Finset.mem_univ i)
      have h2 : (0 : ℝ) ≤ ((lamLo lo : ℚ) : ℝ) := Rat.cast_nonneg.2 (sq_nonneg _)
      have h3 : (0 : ℝ) < (2 * (Modes.piHi : ℝ) * slowGrowth) ^ 2 := by
        norm_num [Modes.piHi, slowGrowth]
      linarith [not_lt.1 hi]
    · intro h1; simp at h1

/-- Casting `A v` to the reals. -/
theorem cast_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    (fun i => ((A *ᵥ v) i : ℝ)) = A.map (Rat.castHom ℝ) *ᵥ fun i => (v i : ℝ) := by
  ext i
  exact RingHom.map_mulVec (Rat.castHom ℝ) A v i

/-- Casting `v ⬝ w` to the reals. -/
theorem cast_dot {n : ℕ} (v w : Fin n → ℚ) :
    ((v ⬝ᵥ w : ℚ) : ℝ) = (fun i => (v i : ℝ)) ⬝ᵥ fun i => (w i : ℝ) :=
  RingHom.map_dotProduct (Rat.castHom ℝ) v w

/-- **A computed mode shape is close to the true one.** For a shape claim `(k, lo, hi, v, mac)`
and every full set of modes, exactly one mode has `λ` in the window `[a, b)` (with
`a = (2 piHi lo)²`, `b = (2 piLo hi)²`), exactly `k − 1` modes lie below it, and the MAC between
`v` and that mode is at least `mac`: `mac · vᵀMv ≤ (φᵀ M v)²`, where `φ` is the mode (scaled so
that `φᵀ M φ = 1`). -/
theorem VerifiedModeFrequencies.shape (V : VerifiedModeFrequencies)
    (B : ModeCount.ModeBasis V.Kr V.Mr) {k : ℕ} {lo hi mac : ℚ} {v : Fin V.n → ℚ}
    (hs : (k, lo, hi, v, mac) ∈ V.shapes) :
    ∃ i, ((lamLo lo : ℝ) ≤ B.lam i ∧ B.lam i < lamHi hi) ∧
      (∀ j, ((lamLo lo : ℝ) ≤ B.lam j ∧ B.lam j < lamHi hi) → j = i) ∧
      (Finset.univ.filter fun j => B.lam j < (lamLo lo : ℝ)).card = k - 1 ∧
      (mac : ℝ) * ((fun j => (v j : ℝ)) ⬝ᵥ (V.Mr *ᵥ fun j => (v j : ℝ))) ≤
        ModeShape.coef B (fun j => (v j : ℝ)) i ^ 2 := by
  have h := V.hS _ hs
  simp only [shapeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hk⟩, hq⟩, hγ⟩, -⟩, hw⟩, hρ⟩ := h
  have hw' : MatQ.asMat V.M *ᵥ shW V.K V.M v =
      MatQ.asMat V.K *ᵥ v - shMu V.K V.M v • (MatQ.asMat V.M *ᵥ v) := by
    funext i
    have := hw i
    simp only [MatQ.mulVec_eq, shRhs] at this
    simpa using this
  simp only [MatQ.dot_eq, MatQ.mulVec_eq] at hρ
  -- The counts: `k − 1` modes below `a`, `k` below `b`, so one in the window.
  have ca := card_below_of B ha
  have cb := card_below_of B hb
  have g1 := min_le_left (shMu V.K V.M v - lamLo lo) (lamHi hi - shMu V.K V.M v)
  have g2 := min_le_right (shMu V.K V.M v - lamLo lo) (lamHi hi - shMu V.K V.M v)
  rw [← shGamma] at g1 g2
  have hab : (lamLo lo : ℝ) ≤ lamHi hi := by exact_mod_cast (by linarith : lamLo lo ≤ lamHi hi)
  have cw := ModeShape.card_window B hab
  rw [ca, cb] at cw
  have c1 : (Finset.univ.filter fun i =>
      (lamLo lo : ℝ) ≤ B.lam i ∧ B.lam i < lamHi hi).card = 1 := by omega
  obtain ⟨i, hI⟩ := Finset.card_eq_one.1 c1
  have memi : ∀ j, ((lamLo lo : ℝ) ≤ B.lam j ∧ B.lam j < lamHi hi) ↔ j = i := by
    intro j
    have := congrArg (j ∈ ·) hI
    simpa using this
  refine ⟨i, (memi i).2 rfl, fun j hj => (memi j).1 hj, ca, ?_⟩
  -- The leftover bound, over the reals.
  have hKr : V.Krᵀ = V.Kr := by rw [VerifiedModeFrequencies.Kr, ← Matrix.transpose_map, V.hK']
  have hMr : V.Mrᵀ = V.Mr := by rw [VerifiedModeFrequencies.Mr, ← Matrix.transpose_map, V.hMs']
  have hwr : V.Mr *ᵥ (fun j => (shW V.K V.M v j : ℝ)) =
      V.Kr *ᵥ (fun j => (v j : ℝ)) - (shMu V.K V.M v : ℝ) • (V.Mr *ᵥ fun j => (v j : ℝ)) := by
    rw [VerifiedModeFrequencies.Mr, VerifiedModeFrequencies.Kr, ← cast_mulVec, ← cast_mulVec,
      ← cast_mulVec, hw']
    ext j; simp
  have hγr : (0 : ℝ) ≤ shGamma V.K V.M lo hi v := by exact_mod_cast hγ.le
  have hout := ModeShape.outside_le B hKr hMr hwr (a := lamLo lo) (b := lamHi hi) hγr
    (by exact_mod_cast (by linarith : lamLo lo + shGamma V.K V.M lo hi v ≤ shMu V.K V.M v))
    (by exact_mod_cast (by linarith : shMu V.K V.M v + shGamma V.K V.M lo hi v ≤ lamHi hi))
  have hρr : (fun j => (shW V.K V.M v j : ℝ)) ⬝ᵥ (V.Mr *ᵥ fun j => (shW V.K V.M v j : ℝ)) ≤
      (1 - (mac : ℝ)) * (shGamma V.K V.M lo hi v : ℝ) ^ 2 * (shQ V.M v : ℝ) := by
    rw [VerifiedModeFrequencies.Mr, ← cast_mulVec, ← cast_dot]
    exact_mod_cast hρ
  have hqr : ((shQ V.M v : ℚ) : ℝ) = (fun j => (v j : ℝ)) ⬝ᵥ (V.Mr *ᵥ fun j => (v j : ℝ)) := by
    rw [VerifiedModeFrequencies.Mr, ← cast_mulVec, ← cast_dot, shQ, MatQ.dot_eq, MatQ.mulVec_eq]
  have hsum := ModeShape.sum_coef_sq B (fun j => (v j : ℝ))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => (lamLo lo : ℝ) ≤ B.lam j ∧ B.lam j < lamHi hi), hI, Finset.sum_singleton] at hsum
  have hγpos : (0 : ℝ) < shGamma V.K V.M lo hi v := by exact_mod_cast hγ
  rw [← hqr] at hsum ⊢
  -- `γ² (q − cᵢ²) ≤ (1 − mac) γ² q`, so `mac q ≤ cᵢ²`.
  have key : (shGamma V.K V.M lo hi v : ℝ) ^ 2 *
      ((shQ V.M v : ℝ) - ModeShape.coef B (fun j => (v j : ℝ)) i ^ 2) ≤
      (shGamma V.K V.M lo hi v : ℝ) ^ 2 * ((1 - (mac : ℝ)) * (shQ V.M v : ℝ)) := by
    nlinarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith

end Englib.Cert
