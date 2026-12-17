/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dynamics.Lyapunov
public import Englib.Core.Dynamics.Lyapunov.Continuous
public import Englib.Core.Dynamics.Lyapunov.Disturbance
public import Englib.Core.Dynamics.Lyapunov.Polytopic
public import Englib.Core.Dynamics.Lyapunov.Switched
public import Englib.Core.Elementary.RatAbs

/-!
# Lyapunov certificates: what they mean

The theorems about verified `dlti-lyapunov`, `ctlti-lyapunov` and `dlti-switched-lyapunov`
certificates (`Englib.Cert.Core.Dynamics.Lyapunov`) that need Mathlib. The checker's
certificates over `Rat` are the model's (`LyapunovCertQ.valid_iff` and the like), so the model's
theorems hold for them. Matrices are the checker's functions seen as Mathlib's (`MatQ.asMat`).

## Main statements

* `Cert.VerifiedLyapunov.disturbed_sq_le`, `Cert.VerifiedLyapunov.disturbed_sq_le_inv`: bounds
  under bounded disturbances, common and per state.
* `Cert.VerifiedLyapunov.sq_le`, `Cert.VerifiedLyapunov.sq_le_inv`,
  `Cert.VerifiedLyapunov.tendsto_zero`: transient bounds and convergence.
* `Cert.VerifiedCTLyapunov.sq_le`, `Cert.VerifiedCTLyapunov.sq_le_inv`,
  `Cert.VerifiedCTLyapunov.tendsto_zero`: the same for every real solution of `ẋ = A x`.
* `Cert.VerifiedSwitched.sq_le_inv`, `Cert.VerifiedSwitched.robust_sq_le_inv`,
  `Cert.VerifiedSwitched.tendsto_zero`: for every switching sequence, and every matrix in the
  convex hull of the modes.
-/

@[expose] public section

open Matrix Englib.StateSpace

namespace Englib.Cert

/-- `P · Pinv = 1` as Mathlib matrices, from the checker's entry-by-entry check. -/
theorem pinv_model {n : ℕ} {P Pinv : Fin n → Fin n → ℚ}
    (h : MatQ.Same (MatQ.mul P Pinv) MatQ.one) : MatQ.asMat P * MatQ.asMat Pinv = 1 := by
  have e := MatQ.same_iff.1 h
  rw [MatQ.mul_eq, MatQ.one_eq] at e
  exact e

/-- The checker's `γ` is `Σᵢ Σⱼ |Pᵢⱼ| δᵢ δⱼ`. -/
theorem disturbanceGain_eq {n : ℕ} (P : Fin n → Fin n → ℚ) (δ : Fin n → ℚ) :
    disturbanceGain P δ = ∑ i, ∑ j, |P i j| * δ i * δ j := by
  simp only [disturbanceGain, MatQ.sum_eq, Rat.abs_eq_abs]

/-- The verified certificate is valid for the model (`LyapunovCert.Valid`). -/
theorem VerifiedLyapunov.valid_model (V : VerifiedLyapunov) :
    V.cert.toCert.Valid (MatQ.asMat V.A) :=
  LyapunovCertQ.valid_iff.1 V.valid

/-- **Bounded disturbances**: every trajectory of `x[k+1] = A x[k] + w[k]` with
`|w[k]ᵢ| ≤ δᵢ` obeys `x[k]ᵢ² ≤ (ρ'ᵏ V(x[0]) + (1 + 1/η) γ / (1 − ρ')) / ε`,
`ρ' = (1 + η) ρ`. -/
theorem VerifiedLyapunov.disturbed_sq_le (V : VerifiedLyapunov) {δ : Fin V.n → ℚ} {η γ : ℚ}
    (hd : V.disturbance = some (δ, η, γ)) {x w : ℕ → Fin V.n → ℚ}
    (hx : ∀ k, x (k + 1) = MatQ.asMat V.A *ᵥ x k + w k) (hw : ∀ k i, |w k i| ≤ δ i) (k : ℕ)
    (i : Fin V.n) :
    x k i ^ 2 ≤ (((1 + η) * V.cert.rho) ^ k * quadForm V.cert.toCert.P (x 0) +
      (1 + 1 / η) * γ / (1 - (1 + η) * V.cert.rho)) / V.cert.eps := by
  obtain ⟨hη, hρ, hγ⟩ := V.disturbance_spec δ η γ hd
  refine V.valid_model.disturbed_sq_le hx (fun k => ?_) hη hρ k i
  rw [hγ, disturbanceGain_eq]
  exact StateSpace.quadForm_le_of_abs_le _ (hw k)

/-- **Bounded disturbances, one bound per state**: the same trajectories obey
`x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ (ρ'ᵏ V(x[0]) + (1 + 1/η) γ / (1 − ρ'))`, so state `i` ends up within
`(P⁻¹)ᵢᵢ (1 + 1/η) γ / (1 − ρ')` (never more than the common bound of `disturbed_sq_le`). -/
theorem VerifiedLyapunov.disturbed_sq_le_inv (V : VerifiedLyapunov) {δ : Fin V.n → ℚ}
    {η γ : ℚ} (hd : V.disturbance = some (δ, η, γ)) {x w : ℕ → Fin V.n → ℚ}
    (hx : ∀ k, x (k + 1) = MatQ.asMat V.A *ᵥ x k + w k) (hw : ∀ k i, |w k i| ≤ δ i) (k : ℕ)
    (i : Fin V.n) :
    x k i ^ 2 ≤ V.Pinv i i * (((1 + η) * V.cert.rho) ^ k * quadForm V.cert.toCert.P (x 0) +
      (1 + 1 / η) * γ / (1 - (1 + η) * V.cert.rho)) := by
  obtain ⟨hη, hρ, hγ⟩ := V.disturbance_spec δ η γ hd
  refine V.valid_model.disturbed_sq_le_inv (pinv_model V.Pinv_spec) hx (fun k => ?_) hη hρ k i
  rw [hγ, disturbanceGain_eq]
  exact StateSpace.quadForm_le_of_abs_le _ (hw k)

/-- Every verified certificate gives the transient bound `(Aᵏ x)ᵢ² ≤ ρᵏ V(x) / ε`. -/
theorem VerifiedLyapunov.sq_le (V : VerifiedLyapunov) (x : Fin V.n → ℚ) (k : ℕ) (i : Fin V.n) :
    ((MatQ.asMat V.A ^ k) *ᵥ x) i ^ 2 ≤
      V.cert.rho ^ k * quadForm V.cert.toCert.P x / V.cert.eps :=
  V.valid_model.sq_le x k i

/-- The tighter transient bound, one per state: `(Aᵏ x)ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x)`. -/
theorem VerifiedLyapunov.sq_le_inv (V : VerifiedLyapunov) (x : Fin V.n → ℚ) (k : ℕ)
    (i : Fin V.n) :
    ((MatQ.asMat V.A ^ k) *ᵥ x) i ^ 2 ≤
      V.Pinv i i * (V.cert.rho ^ k * quadForm V.cert.toCert.P x) :=
  V.valid_model.sq_le_inv (pinv_model V.Pinv_spec) x k i

/-- Every verified certificate gives convergence to `0`. -/
theorem VerifiedLyapunov.tendsto_zero (V : VerifiedLyapunov) (x : Fin V.n → ℚ) (i : Fin V.n) :
    Filter.Tendsto (fun k => ((MatQ.asMat V.A ^ k) *ᵥ x) i) Filter.atTop (nhds 0) :=
  V.valid_model.tendsto_zero x i

/-- The verified certificate is valid for the model (`CTLyapunovCert.Valid`). -/
theorem VerifiedCTLyapunov.valid_model (V : VerifiedCTLyapunov) :
    V.cert.toCert.Valid (MatQ.asMat V.A) :=
  CTLyapunovCertQ.valid_iff.1 V.valid

/-- The certificate over `ℝ`, where solutions of `ẋ = A x` live. -/
def VerifiedCTLyapunov.real (V : VerifiedCTLyapunov) : CTLyapunovCert (Fin V.n) ℝ :=
  ⟨V.cert.toCert.P.map Rat.cast, V.cert.eps, V.cert.alpha, V.cert.toCert.L₁.map Rat.cast,
    fun i => (V.cert.D₁ i : ℝ), V.cert.toCert.L₂.map Rat.cast, fun i => (V.cert.D₂ i : ℝ)⟩

/-- Every real solution of `ẋ = A x` obeys `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0`. -/
theorem VerifiedCTLyapunov.sq_le (V : VerifiedCTLyapunov) {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x ((MatQ.asMat V.A).map (Rat.cast : ℚ → ℝ) *ᵥ x t) t) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin V.n) :
    x t i ^ 2 ≤ Real.exp (-(2 * (V.cert.alpha : ℝ)) * t) * quadForm V.real.P (x 0) /
      (V.cert.eps : ℝ) :=
  V.valid_model.map_rat.sq_le hx ht i

/-- The tighter transient bound, one per state: every real solution of `ẋ = A x` obeys
`x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} V(x(0))` for `t ≥ 0`. -/
theorem VerifiedCTLyapunov.sq_le_inv (V : VerifiedCTLyapunov) {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x ((MatQ.asMat V.A).map (Rat.cast : ℚ → ℝ) *ᵥ x t) t) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin V.n) :
    x t i ^ 2 ≤ (V.Pinv i i : ℝ) *
      (Real.exp (-(2 * (V.cert.alpha : ℝ)) * t) * quadForm V.real.P (x 0)) := by
  have hG : (MatQ.asMat V.cert.P).map (Rat.cast : ℚ → ℝ) *
      (MatQ.asMat V.Pinv).map (Rat.cast : ℚ → ℝ) = 1 := by
    have e := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) (pinv_model V.Pinv_spec)
    simpa [RingHom.map_mul] using e
  exact V.valid_model.map_rat.sq_le_inv hG hx ht i

/-- Every real solution of `ẋ = A x` tends to `0`. -/
theorem VerifiedCTLyapunov.tendsto_zero (V : VerifiedCTLyapunov) {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x ((MatQ.asMat V.A).map (Rat.cast : ℚ → ℝ) *ᵥ x t) t)
    (i : Fin V.n) : Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  V.valid_model.map_rat.tendsto_zero hx i

/-- The verified certificate is valid for the model (`SwitchedLyapunovCert.Valid`). -/
theorem VerifiedSwitched.valid_model (V : VerifiedSwitched) :
    V.cert.toCert.Valid fun k => MatQ.asMat (V.A k) :=
  SwitchedLyapunovCertQ.valid_iff.1 V.valid

/-- Every trajectory of `x[k+1] = A_{s(k)} x[k]`, for every switching sequence `s`, obeys
`x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])`. -/
theorem VerifiedSwitched.sq_le_inv (V : VerifiedSwitched) {s : ℕ → Fin V.m}
    {x : ℕ → Fin V.n → ℚ} (hx : ∀ k, x (k + 1) = MatQ.asMat (V.A (s k)) *ᵥ x k) (k : ℕ)
    (i : Fin V.n) :
    x k i ^ 2 ≤ V.Pinv i i * (V.cert.rho ^ k * quadForm V.cert.toCert.P (x 0)) :=
  V.valid_model.sq_le_inv (pinv_model V.Pinv_spec) hx k i

/-- **Bounded uncertain parameters**: every trajectory of `x[k+1] = M[k] x[k]`, with each
`M[k]` in the convex hull of the modes (for a model affine in parameters known within bounds,
the corner matrices; the parameters may change at every step), obeys
`x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])`. -/
theorem VerifiedSwitched.robust_sq_le_inv (V : VerifiedSwitched)
    {M : ℕ → Matrix (Fin V.n) (Fin V.n) ℚ}
    (hM : ∀ k, M k ∈ convexHull ℚ (Set.range fun j => MatQ.asMat (V.A j)))
    {x : ℕ → Fin V.n → ℚ} (hx : ∀ k, x (k + 1) = M k *ᵥ x k) (k : ℕ) (i : Fin V.n) :
    x k i ^ 2 ≤ V.Pinv i i * (V.cert.rho ^ k * quadForm V.cert.toCert.P (x 0)) :=
  (sq_le_inv_mul_quadForm V.valid_model.symm V.valid_model.quadForm_nonneg
      (pinv_model V.Pinv_spec) (x k) i).trans
    (mul_le_mul_of_nonneg_left (V.valid_model.decay_of_mem_convexHull hM hx k)
      (inv_diag_nonneg V.valid_model.quadForm_nonneg (pinv_model V.Pinv_spec) i))

/-- Every trajectory tends to `0`, for every switching sequence. -/
theorem VerifiedSwitched.tendsto_zero (V : VerifiedSwitched) {s : ℕ → Fin V.m}
    {x : ℕ → Fin V.n → ℚ} (hx : ∀ k, x (k + 1) = MatQ.asMat (V.A (s k)) *ᵥ x k)
    (i : Fin V.n) : Filter.Tendsto (fun k => x k i) Filter.atTop (nhds 0) :=
  V.valid_model.tendsto_zero hx i

end Englib.Cert
