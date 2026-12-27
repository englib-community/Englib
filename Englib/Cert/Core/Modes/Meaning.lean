/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Modes
public import Englib.Core.Modes

/-!
# Certificates of natural frequencies kept out of bands: what they mean

The theorems about verified `frequency-bands` certificates (`Englib.Cert.Core.Modes`) that need
Mathlib. The checker's `LDLᵀ` certificate is the model's (`Stability.ldlCertQ_iff`) and its
matrices are Mathlib's (`MatQ.asMat`), so the theorems of `Englib.Core.Modes` hold for them.

## Main statements

* `Cert.posDef_of_ldlOk`, `Cert.eq_of_invOk`, `Cert.bandMat_eq`, `Cert.shiftMat_eq`: the checks
  in Mathlib's words.
* `Cert.VerifiedFrequencyBands.out_of_bands`: **no real mode has its frequency in a band**.
* `Cert.VerifiedFrequencyBands.above_ok`: **every real mode has its frequency above `above`**.
-/

@[expose] public section

namespace Englib.Cert

open Englib.Run Englib.Cert Matrix

/-- A matrix that passes `ldlOk` is positive definite, with real entries. -/
theorem posDef_of_ldlOk {n : ℕ} {A : Fin n → Fin n → ℚ} (h : ldlOk A = true) :
    Stability.PosDef ((MatQ.asMat A).map (Rat.castHom ℝ)) := by
  simp only [ldlOk, decide_eq_true_eq, Stability.ldlCertQ_iff] at h
  exact (Modes.LDLCert.cast h).posDef

/-- `invOk Z M` means `Z M = 1`. -/
theorem eq_of_invOk {n : ℕ} {Z M : Fin n → Fin n → ℚ} (h : invOk Z M = true) :
    MatQ.asMat Z * MatQ.asMat M = 1 := by
  simp only [invOk, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_const] at h
  have h' : MatQ.mul Z M = MatQ.one := funext fun i => funext fun j => h i j
  rw [MatQ.mul_eq, MatQ.one_eq] at h'
  exact h'

/-- The checker's band matrix is `K Z K − (a + b) K + a b M`. -/
theorem bandMat_eq {n : ℕ} (K M Z : Fin n → Fin n → ℚ) (a b : ℚ) :
    MatQ.asMat (bandMat K M Z a b) =
      MatQ.asMat K * MatQ.asMat Z * MatQ.asMat K - (a + b) • MatQ.asMat K +
        (a * b) • MatQ.asMat M := by
  simp only [bandMat, MatQ.memo_eq, MatQ.add_eq, MatQ.sub_eq, MatQ.mul_eq, MatQ.smul_eq]

/-- The checker's shifted matrix is `K − σ M`. -/
theorem shiftMat_eq {n : ℕ} (K M : Fin n → Fin n → ℚ) (σ : ℚ) :
    MatQ.asMat (shiftMat K M σ) = MatQ.asMat K - σ • MatQ.asMat M := by
  simp only [shiftMat, MatQ.memo_eq, MatQ.sub_eq, MatQ.smul_eq]

/-- The stiffness matrix with real entries. -/
noncomputable def VerifiedFrequencyBands.Kr (V : VerifiedFrequencyBands) :
    Matrix (Fin V.n) (Fin V.n) ℝ := (MatQ.asMat V.K).map (Rat.castHom ℝ)

/-- The mass matrix with real entries. -/
noncomputable def VerifiedFrequencyBands.Mr (V : VerifiedFrequencyBands) :
    Matrix (Fin V.n) (Fin V.n) ℝ := (MatQ.asMat V.M).map (Rat.castHom ℝ)

/-- `K Z K − (a + b) K + a b M` with real entries. -/
theorem map_bandMat {n : ℕ} (K M Z : Matrix (Fin n) (Fin n) ℚ) (a b : ℚ) :
    (K * Z * K - (a + b) • K + (a * b) • M).map (Rat.castHom ℝ) =
      K.map (Rat.castHom ℝ) * Z.map (Rat.castHom ℝ) * K.map (Rat.castHom ℝ) -
        ((a : ℝ) + b) • K.map (Rat.castHom ℝ) + ((a : ℝ) * b) • M.map (Rat.castHom ℝ) := by
  have hs : ∀ (c : ℚ) (A : Matrix (Fin n) (Fin n) ℚ),
      (c • A).map (Rat.castHom ℝ) = (c : ℝ) • A.map (Rat.castHom ℝ) := by
    intro c A; ext i j; simp
  change (Rat.castHom ℝ).mapMatrix (K * Z * K - (a + b) • K + (a * b) • M) = _
  simp only [map_add, map_sub, map_mul, RingHom.mapMatrix_apply, hs]
  push_cast
  rfl

/-- `K − σ M` with real entries. -/
theorem map_shift {n : ℕ} (K M : Matrix (Fin n) (Fin n) ℚ) (σ : ℚ) :
    (K - σ • M).map (Rat.castHom ℝ) = K.map (Rat.castHom ℝ) - (σ : ℝ) • M.map (Rat.castHom ℝ) := by
  ext i j; simp

/-- **No real mode has its frequency in a band**: for every band `[fa, fb]` of the certificate and
every `φ ≠ 0` with `K φ = λ M φ` and `λ ≥ 0`, the frequency `√λ / 2π` is not in `[fa, fb]`. -/
theorem VerifiedFrequencyBands.out_of_bands (V : VerifiedFrequencyBands) {fa fb : ℚ}
    (hb : (fa, fb) ∈ V.bands) {lam : ℝ} {φ : Fin V.n → ℝ} (hφ : φ ≠ 0)
    (he : V.Kr *ᵥ φ = lam • (V.Mr *ᵥ φ)) (h0 : 0 ≤ lam) :
    ¬ ((fa : ℝ) ≤ Modes.freq lam ∧ Modes.freq lam ≤ fb) := by
  obtain ⟨hfa, -, hok⟩ := V.hB _ hb
  have hZ : (MatQ.asMat V.Z).map (Rat.castHom ℝ) * V.Mr = 1 := by
    rw [VerifiedFrequencyBands.Mr, ← Matrix.map_mul, eq_of_invOk V.hZ,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hB := posDef_of_ldlOk hok
  rw [bandMat_eq, map_bandMat] at hB
  have := Modes.out_of_band hZ (posDef_of_ldlOk V.hM) hB hφ he
  refine Modes.freq_out_of_band (by exact_mod_cast hfa) h0 ?_
  simpa [bandLam] using this

/-- What `steadyOk` proves: every mode has `λ > −(2 piHi slowGrowth)²`. -/
theorem lam_gt_of_steadyOk {n : ℕ} {K M : Fin n → Fin n → ℚ} (hM : ldlOk M = true)
    (h : steadyOk K M = true) {lam : ℝ} {φ : Fin n → ℝ} (hφ : φ ≠ 0)
    (he : (MatQ.asMat K).map (Rat.castHom ℝ) *ᵥ φ =
      lam • ((MatQ.asMat M).map (Rat.castHom ℝ) *ᵥ φ)) :
    -(2 * (Modes.piHi : ℝ) * slowGrowth) ^ 2 < lam := by
  have hS := posDef_of_ldlOk h
  rw [shiftMat_eq, map_shift] at hS
  simpa using Modes.above (posDef_of_ldlOk hM) hS hφ he

/-- **No mode is unstable**, but for a growth slower than `slowGrowth` (hertz, for `√−λ / 2π`):
the frequencies of the claim are those of vibrations, not the made-up value `√λ = 0` that a
negative `λ` has in Lean. -/
theorem VerifiedFrequencyBands.steady (V : VerifiedFrequencyBands) {lam : ℝ}
    {φ : Fin V.n → ℝ} (hφ : φ ≠ 0) (he : V.Kr *ᵥ φ = lam • (V.Mr *ᵥ φ)) :
    -(2 * (Modes.piHi : ℝ) * slowGrowth) ^ 2 < lam := by
  match ha : V.above with
  | none => exact lam_gt_of_steadyOk V.hM (V.hSteady ha) hφ he
  | some f0 =>
    have hS := posDef_of_ldlOk (V.hA f0 ha)
    rw [shiftMat_eq, map_shift] at hS
    have h1 := Modes.above (posDef_of_ldlOk V.hM) hS hφ he
    have h2 : (0 : ℝ) ≤ (((2 * Modes.piHi * f0) ^ 2 : ℚ) : ℝ) :=
      Rat.cast_nonneg.2 (sq_nonneg _)
    exact (neg_nonpos.2 (sq_nonneg _)).trans_lt (h2.trans_lt h1)

/-- **Every real mode has its frequency above `above`.** -/
theorem VerifiedFrequencyBands.above_ok (V : VerifiedFrequencyBands) {f0 : ℚ}
    (ha : V.above = some f0) {lam : ℝ} {φ : Fin V.n → ℝ} (hφ : φ ≠ 0)
    (he : V.Kr *ᵥ φ = lam • (V.Mr *ᵥ φ)) : (f0 : ℝ) < Modes.freq lam := by
  have hS := posDef_of_ldlOk (V.hA f0 ha)
  rw [shiftMat_eq, map_shift] at hS
  have := Modes.above (posDef_of_ldlOk V.hM) hS hφ he
  exact Modes.freq_above (by simpa using this)

end Englib.Cert
