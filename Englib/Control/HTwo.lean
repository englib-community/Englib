/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.HTwo.Defs
public import Englib.Core.MatQ
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Englib.Core.Dynamics.StateSpace
public import Englib.Core.QuadForm

/-!
# Performance certificates: the `H₂` norm

`H∞` bounds the worst disturbance; `H₂` measures the **typical** one. For
`x[k+1] = A x[k] + B w[k]`, `z[k] = C x[k] + D w[k]`, kick the system at rest with a unit
impulse on input `j` (`w[0] = e_j`, then nothing) and add up the output energy
`Σ_k |z[k]|²`; the sum of these energies over all inputs is the squared `H₂` norm. It is also
the average of `|z|²` when every input is independent white noise of unit variance: the
variance of a position under random shaking, the mean square of a tracking error under
sensor noise.

An **`H₂` certificate** is a matrix `P ≽ 0` and a number `ν` such that

`P − AᵀPA − CᵀC ≽ 0`   and   `trace(BᵀPB + DᵀD) ≤ ν`,

with `LDLᵀ` factorisations for both matrices. Then `V(x) = xᵀ P x` bounds the output energy
of every free motion, and the impulse responses together have energy at most `ν`.

## Main definitions

* `StateSpace.h2Matrix G P`: `P − AᵀPA − CᵀC`.
* `StateSpace.impulse j`: the unit impulse on input `j`.
* `StateSpace.H2Cert`, `StateSpace.H2Cert.Valid` (decidable over `ℚ`).

## Main statements

* `StateSpace.traj_succ_shift`: one step, then the rest of the trajectory.
* `StateSpace.quadForm_mulVec_single`: `V(B e_j) = (BᵀPB)ⱼⱼ`.
* `StateSpace.H2Cert.Valid.free_energy_le`: without input, `Σ_{k<N} |z[k]|² ≤ V(x[0])`.
* `StateSpace.H2Cert.Valid.impulse_energy_le`: from rest,
  `Σ_j Σ_{k<N} |z_j[k]|² ≤ ν` for the impulse responses `z_j`, for every horizon `N`.

## Implementation notes

The library proves the deterministic definition (impulse responses), not the statement about
white noise, which needs probability theory. `ν` is an upper bound on the squared norm, not
the norm itself, and the certificate by itself is not a proof of stability (a part of the
state that `z` does not see may grow).

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

H2 norm, impulse response, output energy, observability Gramian, white noise, certificate

## Summary

- Contents: performance under random disturbances: the `H₂` norm (energy of the impulse responses,
  mean square output under white noise)
- Results: free motions: `Σ |z|² ≤ V(x₀)`; impulse responses: **total energy `≤ ν`** for every
  horizon

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset

namespace Englib

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι ο : Type} [Fintype σ] [Fintype ι] [Fintype ο] [DecidableEq σ] [DecidableEq ι]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ο] [DecidableEq σ] [DecidableEq ι] in
/-- A trajectory is one step from `x₀`, then the trajectory from the next state under the
rest of the input sequence. -/
theorem traj_succ_shift (G : StateSpace K σ ι ο) (x₀ : σ → K) (u : ℕ → ι → K) (k : ℕ) :
    G.traj x₀ u (k + 1) = G.traj (G.step x₀ (u 0)) (fun i => u (i + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [traj_succ, ih, traj_succ]

/-- The unit impulse on input `j`: `w[0] = e_j`, and `w[k] = 0` afterwards. -/
def impulse (j : ι) (k : ℕ) : ι → K := if k = 0 then Pi.single j 1 else 0

/-- The `H₂` matrix `P − AᵀPA − CᵀC` of `G` for `P`. -/
def h2Matrix (G : StateSpace K σ ι ο) (P : Matrix σ σ K) : Matrix σ σ K :=
  P - G.Aᵀ * P * G.A - G.Cᵀ * G.C

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] [DecidableEq ι] in
/-- `xᵀ (P − AᵀPA − CᵀC) x = V(x) − V(A x) − |C x|²`. -/
theorem quadForm_h2Matrix (G : StateSpace K σ ι ο) (P : Matrix σ σ K) (x : σ → K) :
    quadForm (h2Matrix G P) x = quadForm P x - quadForm P (G.A *ᵥ x) -
      (G.C *ᵥ x) ⬝ᵥ (G.C *ᵥ x) := by
  simp only [quadForm, h2Matrix, sub_mulVec, dotProduct_sub, ← mulVec_mulVec]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose]

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
/-- `V(B e_j) = (BᵀPB)ⱼⱼ`: the stored energy right after an impulse on input `j`. -/
theorem quadForm_mulVec_single (B : Matrix σ ι K) (P : Matrix σ σ K) (j : ι) :
    quadForm P (B *ᵥ Pi.single j 1) = (Bᵀ * P * B) j j := by
  rw [mulVec_single_one]
  simp only [quadForm, Matrix.mul_apply, transpose_apply, dotProduct, mulVec, col_apply,
    sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
/-- The output energies of the impulses add up to `trace(BᵀPB + DᵀD)`. -/
theorem sum_impulse_start (G : StateSpace K σ ι ο) (P : Matrix σ σ K) :
    ∑ j, (G.D *ᵥ Pi.single j 1 ⬝ᵥ G.D *ᵥ Pi.single j 1 +
      quadForm P (G.B *ᵥ Pi.single j 1)) = trace (G.Bᵀ * P * G.B + G.Dᵀ * G.D) := by
  have hB := quadForm_mulVec_single G.B P
  have hD : ∀ j, G.D *ᵥ Pi.single j 1 ⬝ᵥ G.D *ᵥ Pi.single j 1 = (G.Dᵀ * G.D) j j :=
    fun j => by
      rw [mulVec_single_one]
      simp only [Matrix.mul_apply, transpose_apply, dotProduct, col_apply]
  simp only [hB, hD, trace, Matrix.diag, Matrix.add_apply, sum_add_distrib, add_comm]

/-- An `H₂` certificate: `P ≽ 0`, `P − AᵀPA − CᵀC ≽ 0` (each by `LDLᵀ`) and a bound `ν`. -/
structure H2Cert (σ K : Type) where
  /-- The output-energy matrix; `V(x) = xᵀ P x`. -/
  P : Matrix σ σ K
  /-- The claimed bound on the squared `H₂` norm. -/
  nu : K
  /-- Factor of `P`. -/
  L₀ : Matrix σ σ K
  /-- Diagonal for `P`. -/
  D₀ : σ → K
  /-- Factor of `P − AᵀPA − CᵀC`. -/
  L : Matrix σ σ K
  /-- Diagonal for `P − AᵀPA − CᵀC`. -/
  D : σ → K

namespace H2Cert

/-- Validity of an `H₂` certificate for `G`. -/
def Valid (G : StateSpace K σ ι ο) (c : H2Cert σ K) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (h2Matrix G c.P) c.L c.D ∧
    trace (G.Bᵀ * c.P * G.B + G.Dᵀ * G.D) ≤ c.nu

instance (G : StateSpace K σ ι ο) (c : H2Cert σ K) :
    Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

variable {G : StateSpace K σ ι ο} {c : H2Cert σ K}

omit [DecidableEq ι] in
/-- **Output energy of a free motion**: without input, from any `x₀` and for every horizon,
`Σ_{k<N} |z[k]|² ≤ V(x₀)`. -/
theorem Valid.free_energy_le (h : c.Valid G) (x₀ : σ → K) (N : ℕ) :
    ∑ k ∈ range N, G.outputs x₀ 0 k ⬝ᵥ G.outputs x₀ 0 k ≤ quadForm c.P x₀ := by
  have key : ∀ N, quadForm c.P (G.traj x₀ 0 N) +
      ∑ k ∈ range N, G.outputs x₀ 0 k ⬝ᵥ G.outputs x₀ 0 k ≤ quadForm c.P x₀ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, traj_succ]
      have := h.2.1.nonneg (G.traj x₀ 0 N)
      rw [quadForm_h2Matrix] at this
      simp only [outputs, output, step, Pi.zero_apply, mulVec_zero, add_zero] at ih ⊢
      linarith
  linarith [key N, h.1.nonneg (G.traj x₀ 0 N)]

/-- **`H₂` bound**: from rest, the impulse responses `z_j` on every input `j` have total
energy `Σ_j Σ_{k<N} |z_j[k]|² ≤ ν`, for every horizon `N`. -/
theorem Valid.impulse_energy_le (h : c.Valid G) (N : ℕ) :
    ∑ j, ∑ k ∈ range N, G.outputs 0 (impulse j) k ⬝ᵥ G.outputs 0 (impulse j) k ≤ c.nu := by
  refine le_trans ?_ (le_of_eq_of_le (sum_impulse_start G c.P) h.2.2)
  refine sum_le_sum fun j _ => ?_
  cases N with
  | zero =>
    simp only [range_zero, sum_empty]
    exact add_nonneg (sum_nonneg fun i _ => mul_self_nonneg _) (h.1.nonneg _)
  | succ N =>
    rw [sum_range_succ']
    have hs : ∀ k, G.outputs 0 (impulse j) (k + 1) =
        G.outputs (G.B *ᵥ Pi.single j 1) 0 k := fun k => by
      simp only [outputs, traj_succ_shift, impulse, step, mulVec_zero, zero_add,
        Nat.add_one_ne_zero, ite_false]
      rfl
    simp only [hs]
    have h0 : G.outputs 0 (impulse j) 0 = G.D *ᵥ Pi.single j 1 := by
      simp [outputs, output, impulse]
    rw [h0, add_comm]
    exact add_le_add_right (h.free_energy_le _ N) _

end H2Cert

end StateSpace

namespace H2CertQ

variable {n m p : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : H2CertQ n) : StateSpace.H2Cert (Fin n) ℚ := ⟨c.P, c.nu, c.L₀, c.D₀, c.L, c.D⟩

/-- The checker's `traceQ` (over `ℚ`, in `Defs`, written by hand) is `Matrix.trace`. -/
theorem traceQ_eq (M : Fin n → Fin n → ℚ) : traceQ M = Matrix.trace (MatQ.asMat M) := by
  simp only [traceQ, MatQ.sum_eq, Matrix.trace, Matrix.diag]

/-- The checker's `h2Matrix` (over `ℚ`, in `Defs`, written by hand) is `StateSpace.h2Matrix`. -/
theorem h2Matrix_eq (G : DLTIQ n m p) (P : Fin n → Fin n → ℚ) :
    h2Matrix G P = MatQ.ofMat (StateSpace.h2Matrix G.toDLTI P) := by
  simp only [h2Matrix, MatQ.mul_eq, MatQ.transpose_eq, MatQ.sub_eq]
  rfl

/-- The checker's `Valid` (over `ℚ`, in `Defs`, written by hand) is `StateSpace.H2Cert.Valid`. -/
theorem valid_iff {G : DLTIQ n m p} {c : H2CertQ n} : c.Valid G ↔ c.toCert.Valid G.toDLTI := by
  simp only [Valid, StateSpace.H2Cert.Valid, toCert, h2Matrix_eq, MatQ.psdCert_iff, traceQ_eq,
    MatQ.add_eq, MatQ.mul_eq, MatQ.transpose_eq]
  rfl

end H2CertQ

end Englib
