/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.Switched
public import Englib.Core.QuadForm.Convex

/-!
# Bounded uncertain parameters: every matrix in a polytope

A model whose matrix depends on parameters known only within bounds (a mass between 1 and
2 kg, a stiffness within ±10 %) is a family of matrices. When the dependence is affine, every
matrix of the family lies in the **convex hull** of the matrices at the corners of the box of
parameters. Since `A ↦ (A x)ᵀ P (A x)` is convex, a Lyapunov certificate common to the corner
matrices (a switched certificate, `Englib.Core.Dynamics.Lyapunov.Switched`) holds for every
matrix in their hull, even when the parameters change at every step.

## Main statements

* `mulVec_mem_convexHull`: `A ∈ hull S` gives `A x ∈ hull {M x | M ∈ S}`.
* `SwitchedLyapunovCert.Valid.step_of_mem_convexHull`: `V(M x) ≤ ρ V(x)` for every `M` in the
  hull of the modes.
* `SwitchedLyapunovCert.Valid.decay_of_mem_convexHull`: `V(x[k]) ≤ ρᵏ V(x[0])` when each
  `x[k+1] = M[k] x[k]` with `M[k]` in the hull (time-varying parameters).
* `SwitchedLyapunovCert.Valid.sq_le_of_mem_convexHull`: the transient bound `xᵢ² ≤ ρᵏ V(x₀)/ε`.

## Implementation notes

Whether the real matrix lies in the hull of the corner matrices is a modelling question: it
does when the matrix is affine in the parameters (for instance in `1/m` for a mass `m`), and
it need not otherwise. The theorems are about the hull, whatever the parameters.

## Tags

robust stability, polytopic uncertainty, uncertain parameters, convex hull, Lyapunov

## Summary

- Contents: bounded uncertain parameters: every matrix in the convex hull of the corner models,
  possibly changing at every step
- Results: a certificate common to the corners gives **decay and per-state bounds for every matrix
  in their hull**
-/

@[expose] public section

open Matrix

namespace Englib

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ μ : Type} [Fintype σ] [DecidableEq σ]

omit [IsStrictOrderedRing K] [DecidableEq σ] in
/-- **A matrix in a hull moves a vector into the hull of the images**: if `A` is in the convex
hull of `S`, then `A x` is in the convex hull of `{M x | M ∈ S}` (`M ↦ M x` is linear). -/
theorem mulVec_mem_convexHull {A : Matrix σ σ K} {S : Set (Matrix σ σ K)}
    (hA : A ∈ convexHull K S) (x : σ → K) :
    A *ᵥ x ∈ convexHull K ((fun M => M *ᵥ x) '' S) := by
  let f : Matrix σ σ K →ₗ[K] (σ → K) :=
    { toFun := fun M => M *ᵥ x
      map_add' := fun M N => Matrix.add_mulVec M N x
      map_smul' := fun c M => Matrix.smul_mulVec c M x }
  rw [show ((fun M => M *ᵥ x) '' S) = f '' S from rfl, ← f.image_convexHull S]
  exact ⟨A, hA, rfl⟩

namespace StateSpace

namespace SwitchedLyapunovCert

variable {A : μ → Matrix σ σ K} {c : SwitchedLyapunovCert μ σ K}

/-- **One step for every matrix in the hull of the modes**: `V(M x) ≤ ρ V(x)`. -/
theorem Valid.step_of_mem_convexHull (h : c.Valid A) {M : Matrix σ σ K}
    (hM : M ∈ convexHull K (Set.range A)) (x : σ → K) :
    quadForm c.P (M *ᵥ x) ≤ c.rho * quadForm c.P x := by
  refine quadForm_le_of_mem_convexHull h.quadForm_nonneg ?_ (mulVec_mem_convexHull hM x)
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  exact (h.toCert m).step x

/-- **Robust exponential decay**: if `x[k+1] = M[k] x[k]` with every `M[k]` in the convex hull
of the modes (parameters within their bounds, possibly changing at every step), then
`V(x[k]) ≤ ρᵏ V(x[0])`. -/
theorem Valid.decay_of_mem_convexHull (h : c.Valid A) {M : ℕ → Matrix σ σ K}
    (hM : ∀ k, M k ∈ convexHull K (Set.range A)) {x : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = M k *ᵥ x k) (k : ℕ) :
    quadForm c.P (x k) ≤ c.rho ^ k * quadForm c.P (x 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx k, pow_succ', mul_assoc]
    exact (h.step_of_mem_convexHull (hM k) (x k)).trans (mul_le_mul_of_nonneg_left ih h.2.1)

/-- **Robust transient bound**: under the same conditions, `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε`. -/
theorem Valid.sq_le_of_mem_convexHull (h : c.Valid A) {M : ℕ → Matrix σ σ K}
    (hM : ∀ k, M k ∈ convexHull K (Set.range A)) {x : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = M k *ᵥ x k) (k : ℕ) (i : σ) :
    x k i ^ 2 ≤ c.rho ^ k * quadForm c.P (x 0) / c.eps := by
  have hsq : x k i ^ 2 ≤ x k ⬝ᵥ x k := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : 0 ≤ ∑ j ∈ Finset.univ.erase i, x k j * x k j :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg _
    nlinarith
  rw [le_div_iff₀ h.1]
  calc x k i ^ 2 * c.eps ≤ c.eps * (x k ⬝ᵥ x k) := by nlinarith [h.1]
    _ ≤ quadForm c.P (x k) := h.lower _
    _ ≤ c.rho ^ k * quadForm c.P (x 0) := h.decay_of_mem_convexHull hM hx k

end SwitchedLyapunovCert

end StateSpace

end Englib
