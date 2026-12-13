/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.Continuous
public import Englib.Core.Dynamics.StateSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The free response of `ẋ = A x`: the matrix exponential

A system with no input, `ẋ = A x`, started at `x₀`, moves as `x(t) = exp(t A) x₀`. This file
proves that this formula is a solution and that it is the only one. So the theorems about
"any solution" (for example the Lyapunov decay bounds in `Core.Dynamics.Lyapunov.Continuous`)
are about a motion that really exists, for every starting state.

## Main definitions

* `ContLTI.freeResponse A x₀ t`: the state `exp(t A) x₀` at time `t`.

## Main statements

* `ContLTI.freeResponse_zero`: it starts at `x₀`.
* `ContLTI.hasDerivAt_freeResponse`, `ContLTI.freeResponse_isSolution`: it solves `ẋ = A x`
  at every time, before and after `t = 0`.
* `ContLTI.eq_freeResponse`: every solution of `ẋ = A x` is the free response from its own
  starting state, so there is exactly one solution per starting state.
* `CTLyapunovCert.Valid.freeResponse_tendsto_zero`: with a valid continuous-time Lyapunov
  certificate for `A`, every free response goes to zero, whatever the starting state.

## Implementation notes

`exp` is Mathlib's `NormedSpace.exp`, the power series `∑ (t A)ᵏ / k!`, which converges for every
matrix. Its derivative needs a norm on matrices; Mathlib has several and none is the default, so
the proof picks the operator norm for the max norm (`Matrix.linftyOpNormedRing`) inside the proof
only. The statements do not depend on that choice. Uniqueness comes from Mathlib's theorem for
equations whose right-hand side is Lipschitz (`ODE_solution_unique_univ`): `x ↦ A x` is linear,
hence Lipschitz.

This is a model of the equation, over the reals: it says nothing about how well a numerical
integrator follows it.

## Tags

matrix exponential, linear system, free response, existence, uniqueness, ODE

## Summary

- Contents: the motion `x(t) = exp(t A) x₀` of `ẋ = A x` (matrix exponential)
- Results: **it solves the equation**, and **no other motion does**: one per starting state; with a
  Lyapunov certificate, **it returns to rest from every starting state**
-/

@[expose] public section

open Matrix NormedSpace

namespace Englib

namespace ContLTI

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The free response of `ẋ = A x` from the state `x₀`: the state `exp(t A) x₀` at time `t`
(any real `t`, also negative: the system run backwards). `exp` is the matrix exponential, the
series `∑ (t A)ᵏ / k!`. -/
noncomputable def freeResponse (A : Matrix σ σ ℝ) (x₀ : σ → ℝ) (t : ℝ) : σ → ℝ :=
  exp (t • A) *ᵥ x₀

/-- The free response starts at `x₀`: `exp(0) = 1`. -/
@[simp] theorem freeResponse_zero (A : Matrix σ σ ℝ) (x₀ : σ → ℝ) :
    freeResponse A x₀ 0 = x₀ := by
  simp [freeResponse]

/-- The free response solves `ẋ = A x`: at every time `t`, its rate of change is `A` times the
state. -/
theorem hasDerivAt_freeResponse (A : Matrix σ σ ℝ) (x₀ : σ → ℝ) (t : ℝ) :
    HasDerivAt (freeResponse A x₀) (A *ᵥ freeResponse A x₀ t) t := by
  let _ : NormedRing (Matrix σ σ ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix σ σ ℝ) := Matrix.linftyOpNormedAlgebra
  have hM : HasDerivAt (fun u : ℝ => exp (u • A)) (A * exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  -- multiplying by the fixed vector `x₀` is linear, hence continuous (finite dimension)
  let L : Matrix σ σ ℝ →L[ℝ] (σ → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M => M *ᵥ x₀
      map_add' := fun M N => add_mulVec M N x₀
      map_smul' := fun c M => smul_mulVec c M x₀ }
  have h := L.hasFDerivAt.comp_hasDerivAt t hM
  have hd : L (A * exp (t • A)) = A *ᵥ freeResponse A x₀ t := by
    change (A * exp (t • A)) *ᵥ x₀ = _
    rw [freeResponse, mulVec_mulVec]
  exact h.congr_deriv hd

/-- With no input, the free response is a solution of the system `ẋ = A x + B u`. -/
theorem freeResponse_isSolution {ι ο : Type} [Fintype ι] (G : ContLTI σ ι ο) (x₀ : σ → ℝ) :
    G.IsSolution (fun _ => 0) (freeResponse G.A x₀) := by
  intro t
  simpa using hasDerivAt_freeResponse G.A x₀ t

/-- There is no other solution: any `x` that solves `ẋ = A x` (no input) at every time is the
free response from its own starting state `x 0`. -/
theorem eq_freeResponse {ι ο : Type} [Fintype ι] (G : ContLTI σ ι ο) {x : ℝ → σ → ℝ}
    (hx : G.IsSolution (fun _ => 0) x) : x = freeResponse G.A (x 0) := by
  -- `y ↦ A y` is linear, hence Lipschitz (finite dimension)
  let L : (σ → ℝ) →L[ℝ] (σ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin G.A)
  have hv : ∀ _ : ℝ, LipschitzOnWith ‖L‖₊ (fun y => G.A *ᵥ y) Set.univ :=
    fun _ => L.lipschitzWith.lipschitzOnWith
  refine ODE_solution_unique_univ (t₀ := 0) hv (fun t => ⟨?_, trivial⟩)
    (fun t => ⟨hasDerivAt_freeResponse G.A (x 0) t, trivial⟩) (by simp)
  simpa using hx t

end ContLTI

namespace StateSpace.CTLyapunovCert

open Filter Topology

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- With a valid continuous-time Lyapunov certificate for `A`, the system `ẋ = A x` returns to
rest from **every** starting state: each entry of the free response goes to zero as time goes
on. (The certificate theorems hold for any solution; `hasDerivAt_freeResponse` says one exists.)
-/
theorem Valid.freeResponse_tendsto_zero {A : Matrix σ σ ℝ} {c : CTLyapunovCert σ ℝ}
    (h : c.Valid A) (x₀ : σ → ℝ) (i : σ) :
    Tendsto (fun t => ContLTI.freeResponse A x₀ t i) atTop (𝓝 0) :=
  h.tendsto_zero (ContLTI.hasDerivAt_freeResponse A x₀) i

end StateSpace.CTLyapunovCert

end Englib
