/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.Matrix.Block
public import Englib.Core.Dynamics.StateSpace
public import Englib.Core.QuadForm
public import Englib.Core.MatQ
public import Englib.Control.HInfinity.Defs

/-!
# Performance certificates: the bounded-real lemma (`H∞` gain)

Stability says that a system returns to rest. **Performance** says how much it amplifies what
disturbs it. For `x[k+1] = A x[k] + B w[k]`, `z[k] = C x[k] + D w[k]` (a disturbance `w`,
an output `z` that should stay small: a position error, a stress, a temperature), the
**energy gain** `γ` bounds the output energy by the input energy:

`Σ |z[k]|² ≤ γ² Σ |w[k]|²`   (starting at rest),

for every disturbance and every horizon. The smallest such `γ` is the `H∞` norm of the system,
the peak of its frequency response.

A **bounded-real certificate** is a matrix `P ≽ 0` and a number `γ²` such that the block
matrix

`M = [[P − AᵀPA − CᵀC, −(AᵀPB + CᵀD)], [−(BᵀPA + DᵀC), γ² I − BᵀPB − DᵀD]]`

is positive semidefinite (an `LDLᵀ` factorisation with a nonnegative diagonal). Then
`V(x) = xᵀ P x` obeys the **dissipation inequality**
`V(x[k+1]) + |z[k]|² ≤ V(x[k]) + γ² |w[k]|²` at every step, and summing it gives the gain.

## Main definitions

* `StateSpace.brMatrix G P γ²`: the matrix `M` above.
* `StateSpace.BoundedRealCert`, `StateSpace.BoundedRealCert.Valid` (decidable over `ℚ`).

## Main statements

* `BoundedRealCertQ.valid_iff`: the checker's certificate (over `Rat`, without Mathlib) is
  valid exactly when the model's is.
* `StateSpace.quadForm_brMatrix`: `(x, w)ᵀ M (x, w) = V(x) − V(x⁺) + γ² |w|² − |z|²`.
* `StateSpace.BoundedRealCert.Valid.dissipation`: the dissipation inequality.
* `StateSpace.BoundedRealCert.Valid.energy_le`:
  `Σ_{k<N} |z[k]|² ≤ V(x[0]) + γ² Σ_{k<N} |w[k]|²` for every horizon `N`.
* `StateSpace.BoundedRealCert.Valid.gain_le`: from rest, `Σ_{k<N} |z[k]|² ≤ γ² Σ_{k<N} |w[k]|²`.

## Implementation notes

The certificate carries `γ²`, not `γ`, so that everything stays rational. It proves an upper
bound on the gain, not the exact `H∞` norm, and by itself not stability: a system can have a
finite gain from `w` to `z` while a part of its state that `z` does not see grows. The
continuous-time version is future work.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

H-infinity, bounded-real lemma, dissipation inequality, energy gain, performance, certificate

## Summary

- Contents: performance: how much a system amplifies a disturbance (energy gain, `H∞`), bounded-real
  certificates
- Results: **dissipation inequality**; from rest, `Σ |z|² ≤ γ² Σ |w|²` for every disturbance and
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

/-- The bounded-real matrix of `G` for `P` and `γ²` (see the module docstring). -/
def brMatrix (G : StateSpace K σ ι ο) (P : Matrix σ σ K) (g2 : K) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) K :=
  fromBlocks (P - G.Aᵀ * P * G.A - G.Cᵀ * G.C) (-(G.Aᵀ * P * G.B + G.Cᵀ * G.D))
    (-(G.Bᵀ * P * G.A + G.Dᵀ * G.C)) (g2 • 1 - G.Bᵀ * P * G.B - G.Dᵀ * G.D)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
/-- The quadratic form of the bounded-real matrix is the energy balance of one step:
`(x, w)ᵀ M (x, w) = V(x) − V(A x + B w) + γ² |w|² − |C x + D w|²`. -/
theorem quadForm_brMatrix (G : StateSpace K σ ι ο) (P : Matrix σ σ K) (g2 : K)
    (x : σ → K) (w : ι → K) :
    quadForm (brMatrix G P g2) (Sum.elim x w) =
      quadForm P x - quadForm P (G.step x w) + g2 * (w ⬝ᵥ w) -
        G.output x w ⬝ᵥ G.output x w := by
  simp only [quadForm, brMatrix, step, output, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, add_dotProduct,
    mulVec_add, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose]
  ring

/-- A bounded-real certificate: `P ≽ 0` and `M ≽ 0`, each with an `LDLᵀ` factorisation. -/
structure BoundedRealCert (σ ι K : Type) where
  /-- The storage matrix; `V(x) = xᵀ P x`. -/
  P : Matrix σ σ K
  /-- The square of the claimed gain, `γ²`. -/
  gamma2 : K
  /-- Factor of `P`. -/
  L₀ : Matrix σ σ K
  /-- Diagonal for `P`. -/
  D₀ : σ → K
  /-- Factor of the bounded-real matrix `M`. -/
  L : Matrix (σ ⊕ ι) (σ ⊕ ι) K
  /-- Diagonal for `M`. -/
  D : σ ⊕ ι → K

namespace BoundedRealCert

/-- Validity of a bounded-real certificate for `G`. -/
def Valid (G : StateSpace K σ ι ο) (c : BoundedRealCert σ ι K) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (brMatrix G c.P c.gamma2) c.L c.D

instance (G : StateSpace K σ ι ο) (c : BoundedRealCert σ ι K) :
    Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

variable {G : StateSpace K σ ι ο} {c : BoundedRealCert σ ι K}

/-- **Dissipation inequality**: in one step, the stored energy plus the output energy never
exceeds the stored energy before plus `γ²` times the input energy:
`V(x⁺) + |z|² ≤ V(x) + γ² |w|²`. -/
theorem Valid.dissipation (h : c.Valid G) (x : σ → K) (w : ι → K) :
    quadForm c.P (G.step x w) + G.output x w ⬝ᵥ G.output x w ≤
      quadForm c.P x + c.gamma2 * (w ⬝ᵥ w) := by
  have := h.2.nonneg (Sum.elim x w)
  rw [quadForm_brMatrix] at this
  linarith

/-- **Energy bound over any horizon**: along a trajectory from `x₀` driven by `w`,
`Σ_{k<N} |z[k]|² ≤ V(x₀) + γ² Σ_{k<N} |w[k]|²`. -/
theorem Valid.energy_le (h : c.Valid G) (x₀ : σ → K) (w : ℕ → ι → K) (N : ℕ) :
    ∑ k ∈ range N, G.outputs x₀ w k ⬝ᵥ G.outputs x₀ w k ≤
      quadForm c.P x₀ + c.gamma2 * ∑ k ∈ range N, w k ⬝ᵥ w k := by
  have key : ∀ N, quadForm c.P (G.traj x₀ w N) +
      ∑ k ∈ range N, G.outputs x₀ w k ⬝ᵥ G.outputs x₀ w k ≤
      quadForm c.P x₀ + c.gamma2 * ∑ k ∈ range N, w k ⬝ᵥ w k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, traj_succ]
      have := h.dissipation (G.traj x₀ w N) (w N)
      simp only [outputs] at ih ⊢
      linarith
  have hV := h.1.nonneg (G.traj x₀ w N)
  linarith [key N]

/-- **Energy gain at most `γ`**: starting at rest, every disturbance `w` and every horizon `N`
give `Σ_{k<N} |z[k]|² ≤ γ² Σ_{k<N} |w[k]|²`. -/
theorem Valid.gain_le (h : c.Valid G) (w : ℕ → ι → K) (N : ℕ) :
    ∑ k ∈ range N, G.outputs 0 w k ⬝ᵥ G.outputs 0 w k ≤
      c.gamma2 * ∑ k ∈ range N, w k ⬝ᵥ w k := by
  have := h.energy_le 0 w N
  simpa [quadForm] using this

end BoundedRealCert

end StateSpace

/-! ### The checker's definitions are the model's -/

namespace BoundedRealCertQ

variable {n m p : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : BoundedRealCertQ n m) : StateSpace.BoundedRealCert (Fin n) (Fin m) ℚ :=
  ⟨c.P, c.gamma2, c.L₀, c.D₀, c.L, c.D⟩

/-- **The checker's bounded-real matrix is `StateSpace.brMatrix`.** -/
theorem brMatrix_eq (G : DLTIQ n m p) (P : Fin n → Fin n → ℚ) (g2 : ℚ) :
    brMatrix G P g2 = MatQ.ofMat (StateSpace.brMatrix G.toDLTI P g2) := by
  simp only [brMatrix, MatQ.memo_eq, MatQ.mul_eq, MatQ.transpose_eq, MatQ.add_eq, MatQ.sub_eq,
    MatQ.neg_eq, MatQ.smul_eq, MatQ.one_eq, MatQ.fromBlocks_eq]
  rfl

/-- **The checker's validity is the model's.** -/
theorem valid_iff {G : DLTIQ n m p} {c : BoundedRealCertQ n m} :
    c.Valid G ↔ c.toCert.Valid G.toDLTI := by
  simp only [Valid, StateSpace.BoundedRealCert.Valid, toCert, brMatrix_eq, MatQ.psdCert_iff]

end BoundedRealCertQ

end Englib
