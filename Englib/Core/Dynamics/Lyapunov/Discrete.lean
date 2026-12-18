/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ
public import Englib.Core.Dynamics.Lyapunov.Discrete.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Englib.Core.Dynamics.Stability
public import Englib.Core.QuadForm

/-!
# Exact Lyapunov certificates for discrete-time linear systems

For the unforced dynamics `x_{k+1} = A x_k`, a **Lyapunov certificate**
consists of a matrix `P`, rationals `ε > 0` and `0 ≤ ρ < 1`, and two `LDLᵀ`
factorisations with nonnegative diagonals:

* `P − ε I = L₁ D₁ L₁ᵀ`, so `V(x) = xᵀ P x ≥ ε ‖x‖²`;
* `ρ P − Aᵀ P A = L₂ D₂ L₂ᵀ`, so `V(A x) ≤ ρ V(x)`.

## Main definitions

* `StateSpace.LyapunovCert`, `StateSpace.LyapunovCert.Valid` (decidable over
  `ℚ`).

## Main statements

* `LyapunovCertQ.valid_iff`: the checker's certificate (over `Rat`, without Mathlib) is
  valid exactly when the model's is.
Over any ordered field:
* `LyapunovCert.Valid.decay`: `V(Aᵏ x) ≤ ρᵏ V(x)` (exponential decay);
* `LyapunovCert.Valid.sq_le`: every component obeys
  `(Aᵏ x)ᵢ² ≤ ρᵏ V(x) / ε`, an explicit transient bound;
* `LyapunovCert.Valid.sq_le_inv`: the tighter bound `(Aᵏ x)ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x)`, one per
  component;
* `LyapunovCert.Valid.traj_sq_le`: the same bound for the zero-input
  trajectory of a `StateSpace` system.

Over Archimedean fields with the order topology (`ℚ`, `ℝ`):
* `LyapunovCert.Valid.tendsto_zero`: every state component tends to `0`.

## Implementation notes

Everything is polynomial in the data, so certificates are checked exactly
over `ℚ`. Positive semidefiniteness is certified by `LDLᵀ` factorisations
(`PSDCert`, in `Englib.Core.QuadForm`). The
continuous-time counterpart is `Englib.Core.Dynamics.Lyapunov.Continuous`.

Scope: the model `x_{k+1} = A x_k` with exact coefficients. Sampling,
quantisation, saturation, delays, floating-point implementation of the
controller and model uncertainty are outside the statement.

## References

* [A. M. Lyapunov, *The general problem of the stability of motion*][lyapunov1992]
* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

Lyapunov function, exponential stability, discrete time, LDL factorisation,
certificate

## Summary

- Contents: exact Lyapunov certificates (`P`, `ε`, `ρ`, two `LDLᵀ` factorisations)
- Results: **exponential decay** `V(x_k) ≤ ρᵏ V(x₀)`, transient bound per state, **tighter bound for
  each state** `(Aᵏx)ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x)`, **convergence to 0**
-/

@[expose] public section

open Matrix Finset Filter Topology

namespace Englib

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- A Lyapunov certificate for `x ↦ A x` (see the module docstring). -/
structure LyapunovCert (σ K : Type) where
  /-- The Lyapunov matrix; `V(x) = xᵀ P x`. -/
  P : Matrix σ σ K
  /-- Lower bound: `V(x) ≥ ε ‖x‖²`. -/
  eps : K
  /-- Contraction rate: `V(A x) ≤ ρ V(x)`. -/
  rho : K
  /-- Factor of `P − ε I`. -/
  L₁ : Matrix σ σ K
  /-- Diagonal for `P − ε I`. -/
  D₁ : σ → K
  /-- Factor of `ρ P − Aᵀ P A`. -/
  L₂ : Matrix σ σ K
  /-- Diagonal for `ρ P − Aᵀ P A`. -/
  D₂ : σ → K

namespace LyapunovCert

/-- Validity of a Lyapunov certificate for `A`. -/
def Valid (A : Matrix σ σ K) (c : LyapunovCert σ K) : Prop :=
  0 < c.eps ∧ 0 ≤ c.rho ∧ c.rho < 1 ∧
    PSDCert (c.P - c.eps • 1) c.L₁ c.D₁ ∧ PSDCert (c.rho • c.P - Aᵀ * c.P * A) c.L₂ c.D₂

instance (A : Matrix σ σ K) (c : LyapunovCert σ K) : Decidable (c.Valid A) :=
  by unfold Valid; infer_instance

variable {A : Matrix σ σ K} {c : LyapunovCert σ K}

/-- `ε ‖x‖² ≤ V(x)`. -/
theorem Valid.lower (h : c.Valid A) (x : σ → K) : c.eps * (x ⬝ᵥ x) ≤ quadForm c.P x := by
  have := h.2.2.2.1.nonneg x
  rw [quadForm_sub, quadForm_smul, quadForm_one] at this
  linarith

/-- `V ≥ 0`. -/
theorem Valid.quadForm_nonneg (h : c.Valid A) (x : σ → K) : 0 ≤ quadForm c.P x := by
  have hx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact le_trans (mul_nonneg h.1.le hx) (h.lower x)

/-- One step: `V(A x) ≤ ρ V(x)`. -/
theorem Valid.step (h : c.Valid A) (x : σ → K) :
    quadForm c.P (A *ᵥ x) ≤ c.rho * quadForm c.P x := by
  have := h.2.2.2.2.nonneg x
  rw [quadForm_sub, quadForm_smul, ← quadForm_mulVec] at this
  linarith

/-- **Exponential decay**: `V(Aᵏ x) ≤ ρᵏ V(x)`. -/
theorem Valid.decay (h : c.Valid A) (x : σ → K) (k : ℕ) :
    quadForm c.P ((A ^ k) *ᵥ x) ≤ c.rho ^ k * quadForm c.P x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
    exact (h.step _).trans (mul_le_mul_of_nonneg_left ih h.2.1)

/-- **Transient bound**: `(Aᵏ x)ᵢ² ≤ ρᵏ V(x) / ε` for every component `i`. -/
theorem Valid.sq_le (h : c.Valid A) (x : σ → K) (k : ℕ) (i : σ) :
    ((A ^ k) *ᵥ x) i ^ 2 ≤ c.rho ^ k * quadForm c.P x / c.eps := by
  set y := (A ^ k) *ᵥ x
  have hi : y i ^ 2 ≤ y ⬝ᵥ y := by
    rw [sq]
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j))
      (Finset.mem_univ i)
  rw [le_div_iff₀ h.1]
  calc y i ^ 2 * c.eps ≤ (y ⬝ᵥ y) * c.eps := mul_le_mul_of_nonneg_right hi h.1.le
    _ = c.eps * (y ⬝ᵥ y) := mul_comm _ _
    _ ≤ quadForm c.P y := h.lower y
    _ ≤ c.rho ^ k * quadForm c.P x := h.decay x k

omit [IsStrictOrderedRing K] in
/-- The Lyapunov matrix of a valid certificate is symmetric. -/
theorem Valid.symm (h : c.Valid A) : c.Pᵀ = c.P := by
  have e := PSDCert.transpose_eq h.2.2.2.1
  rw [transpose_sub, transpose_smul, transpose_one] at e
  exact sub_left_inj.mp e

/-- **Tighter transient bound, per component**: if `P G = 1` (`G = P⁻¹`), then
`(Aᵏ x)ᵢ² ≤ Gᵢᵢ ρᵏ V(x)`. Since `Gᵢᵢ ≤ 1/ε`, this is never worse than `Valid.sq_le`, and each
state gets its own bound. -/
theorem Valid.sq_le_inv (h : c.Valid A) {G : Matrix σ σ K} (hG : c.P * G = 1) (x : σ → K)
    (k : ℕ) (i : σ) :
    ((A ^ k) *ᵥ x) i ^ 2 ≤ G i i * (c.rho ^ k * quadForm c.P x) :=
  (sq_le_inv_mul_quadForm h.symm h.quadForm_nonneg hG _ i).trans
    (mul_le_mul_of_nonneg_left (h.decay x k) (inv_diag_nonneg h.quadForm_nonneg hG i))

/-- **Asymptotic stability**: every component of `Aᵏ x` tends to `0`. -/
theorem Valid.tendsto_zero [Archimedean K] [TopologicalSpace K] [OrderTopology K]
    (h : c.Valid A) (x : σ → K) (i : σ) :
    Tendsto (fun k => ((A ^ k) *ᵥ x) i) atTop (𝓝 0) := by
  set C := quadForm c.P x / c.eps
  have hC : Tendsto (fun k : ℕ => C * c.rho ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.2.1 h.2.2.1).const_mul C
  have hsq : Tendsto (fun k => ((A ^ k) *ᵥ x) i ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
      (fun k => sq_nonneg _) fun k => ?_
    have := h.sq_le x k i
    simp only [C]
    calc _ ≤ c.rho ^ k * quadForm c.P x / c.eps := this
      _ = quadForm c.P x / c.eps * c.rho ^ k := by ring
  rw [tendsto_order]
  constructor
  · intro a ha
    have hb : (0 : K) < (-a) ^ 2 := pow_pos (by linarith) 2
    filter_upwards [(tendsto_order.1 hsq).2 _ hb] with k hk
    have := (abs_lt_of_sq_lt_sq' hk (by linarith)).1
    linarith
  · intro b hb
    have hb2 : (0 : K) < b ^ 2 := by positivity
    filter_upwards [(tendsto_order.1 hsq).2 _ hb2] with k hk
    exact (abs_lt_of_sq_lt_sq' hk hb.le).2

end LyapunovCert

/-- The transient bound for the zero-input trajectory of a state-space system. -/
theorem LyapunovCert.Valid.traj_sq_le {ι ο : Type} [Fintype ι] (G : StateSpace K σ ι ο)
    {c : LyapunovCert σ K} (h : c.Valid G.A) (x₀ : σ → K) (k : ℕ) (i : σ) :
    G.traj x₀ 0 k i ^ 2 ≤ c.rho ^ k * quadForm c.P x₀ / c.eps := by
  rw [G.traj_zero_input]
  exact h.sq_le x₀ k i

end StateSpace

/-! ### The checker's definitions are the model's -/

namespace LyapunovCertQ

variable {n : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : LyapunovCertQ n) : StateSpace.LyapunovCert (Fin n) ℚ :=
  ⟨c.P, c.eps, c.rho, c.L₁, c.D₁, c.L₂, c.D₂⟩

/-- **The checker's `ρ P − Aᵀ P A` is Mathlib's.** -/
theorem decayMatrix_eq {ι : Type} [MatQ.Enum ι] [MatQ.LawfulEnum ι] [Fintype ι]
    (A P : ι → ι → ℚ) (rho : ℚ) :
    decayMatrix A P rho =
      MatQ.ofMat (rho • MatQ.asMat P - (MatQ.asMat A)ᵀ * MatQ.asMat P * MatQ.asMat A) := by
  simp only [decayMatrix, MatQ.memo_eq, MatQ.mul_eq, MatQ.transpose_eq, MatQ.sub_eq,
    MatQ.smul_eq]

/-- **The checker's validity is the model's.** -/
theorem valid_iff {A : Fin n → Fin n → ℚ} {c : LyapunovCertQ n} :
    c.Valid A ↔ c.toCert.Valid (MatQ.asMat A) := by
  simp only [Valid, StateSpace.LyapunovCert.Valid, toCert, decayMatrix_eq, MatQ.sub_eq,
    MatQ.smul_eq, MatQ.one_eq, MatQ.psdCert_iff]

end LyapunovCertQ

end Englib
