/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Modes.Count
public import Englib.Core.Structure.Stability
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A full set of vibration modes exists

If the stiffness matrix `K` is symmetric and the mass matrix `M` is symmetric and positive
definite, the structure has `n` vibration modes `φ₁ … φₙ`, with `K φᵢ = λᵢ M φᵢ` and
`φᵢᵀ M φⱼ = 1` when `i = j`, 0 otherwise. This is the spectral theorem (Mathlib) applied to
`C⁻¹ K C⁻ᵀ`, where `M = C Cᵀ`.

Here `M` is given with an exact factorisation `M = L D Lᵀ` with `D > 0` (`Stability.LDLCert`),
the form the checkers use; then `C = L √D`.

## Main statements

* `ModeCount.exists_modeBasis`: **a full set of modes exists**.
-/

@[expose] public section

open Matrix

namespace Englib

namespace ModeCount

variable {n : ℕ} {K M L : Matrix (Fin n) (Fin n) ℝ} {D : Fin n → ℝ}

/-- `C = L √D`, so that `M = C Cᵀ`. -/
noncomputable def cfac (L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  L * diagonal fun i => Real.sqrt (D i)

lemma cfac_mul (h : Stability.LDLCert M L D) : cfac L D * (cfac L D)ᵀ = M := by
  obtain ⟨he, hD, -, -⟩ := h
  have hs : (fun i => Real.sqrt (D i) * Real.sqrt (D i)) = D :=
    funext fun i => Real.mul_self_sqrt (hD i).le
  calc cfac L D * (cfac L D)ᵀ
      = L * (diagonal (fun i => Real.sqrt (D i)) * diagonal fun i => Real.sqrt (D i)) * Lᵀ := by
        simp only [cfac, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    _ = M := by rw [diagonal_mul_diagonal, hs, he]

lemma isUnit_cfac (h : Stability.LDLCert M L D) : IsUnit (cfac L D).det := by
  obtain ⟨-, hD, hL, h1⟩ := h
  rw [cfac, det_mul, det_of_isLowerTriangular L fun i j hij => hL i j hij, det_diagonal]
  simp only [h1, Finset.prod_const_one, one_mul]
  exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    (Real.sqrt_pos.2 (hD i)).ne')

/-- **A full set of vibration modes exists** when `K` is symmetric and `M = C Cᵀ` with `C`
invertible. -/
theorem exists_modeBasis_of_factor {C : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = K)
    (hC : IsUnit C.det) (hCC : C * Cᵀ = M) : Nonempty (ModeBasis K M) := by
  set Ci := C⁻¹
  have hCiC : Ci * C = 1 := Matrix.nonsing_inv_mul C hC
  have hCCi : C * Ci = 1 := Matrix.mul_nonsing_inv C hC
  set A := Ci * K * Ciᵀ
  have hAs : Aᵀ = A := by
    simp only [A, transpose_mul, transpose_transpose, hK, Matrix.mul_assoc]
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hAs]
  let b := hA.eigenvectorBasis
  let v : Fin n → Fin n → ℝ := fun j => ⇑(b j)
  have hv : ∀ j, A *ᵥ v j = hA.eigenvalues j • v j := fun j => hA.mulVec_eigenvectorBasis j
  have hinner : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [v, dotProduct_comm] using this
  -- `Cᵀ C⁻ᵀ = 1`.
  have hT : Cᵀ * Ciᵀ = 1 := by rw [← transpose_mul, hCiC, transpose_one]
  refine ⟨⟨fun j => Ciᵀ *ᵥ v j, hA.eigenvalues, fun j => ?_, fun i j => ?_⟩⟩
  · -- `K C⁻ᵀ v = C A v = λ C v`, and `M C⁻ᵀ v = C Cᵀ C⁻ᵀ v = C v`.
    have hMv : M *ᵥ (Ciᵀ *ᵥ v j) = C *ᵥ v j := by
      rw [← hCC, Matrix.mulVec_mulVec, Matrix.mul_assoc, hT, Matrix.mul_one]
    have hKv : K *ᵥ (Ciᵀ *ᵥ v j) = C *ᵥ (A *ᵥ v j) := by
      simp only [A, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hCCi, Matrix.one_mul]
    rw [hMv, hKv, hv, Matrix.mulVec_smul]
  · -- `(C⁻ᵀ vᵢ)ᵀ (C Cᵀ) (C⁻ᵀ vⱼ) = vᵢ ⬝ vⱼ`.
    have hMv : M *ᵥ (Ciᵀ *ᵥ v j) = C *ᵥ v j := by
      rw [← hCC, Matrix.mulVec_mulVec, Matrix.mul_assoc, hT, Matrix.mul_one]
    rw [hMv, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, hCiC,
      Matrix.vecMul_one, hinner]

/-- **A full set of vibration modes exists** when `K` is symmetric and `M = L D Lᵀ` with `D > 0`.
-/
theorem exists_modeBasis (hK : Kᵀ = K) (h : Stability.LDLCert M L D) :
    Nonempty (ModeBasis K M) :=
  exists_modeBasis_of_factor hK (isUnit_cfac h) (cfac_mul h)

end ModeCount

end Englib
