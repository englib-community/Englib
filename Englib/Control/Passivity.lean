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
public import Englib.Control.Passivity.Defs

/-!
# Passivity certificates: a system that cannot create energy

A **passive** system never gives back more energy than it received: springs, masses and
dampers driven by a force and measured by their velocity, circuits of resistors, coils and
capacitors driven by a current and measured by their voltage. For
`x[k+1] = A x[k] + B w[k]`, `z[k] = C x[k] + D w[k]` with as many outputs as inputs (`w` a
force, `z` the matching velocity, so that `w · z` is a power), passivity says that, starting
at rest, the energy supplied is never negative:

`0 ≤ Σ w[k] · z[k]`   for every input and every horizon.

Passivity matters in control because two passive systems connected in feedback stay passive,
whatever their size: a robot arm, a power grid or a structure can be proved stable part by
part. Its strict forms carry two **excesses**, an input excess `ν` and an output excess `ρ`
(margins of dissipation), with the **supply rate**

`s(w, z) = 2 w · z − ν |w|² − ρ |z|²`.

A **passivity certificate** is a matrix `P ≽ 0` and the two numbers `ν`, `ρ` such that

`M = [[P − AᵀPA − ρ CᵀC, Cᵀ − AᵀPB − ρ CᵀD], [C − BᵀPA − ρ DᵀC, D + Dᵀ − BᵀPB − ν I − ρ DᵀD]]`

is positive semidefinite (an `LDLᵀ` factorisation with a nonnegative diagonal). Then
`V(x) = xᵀ P x` (the stored energy) obeys the **dissipation inequality**
`V(x[k+1]) ≤ V(x[k]) + s(w[k], z[k])` at every step, and summing it gives passivity.

## Main definitions

* `StateSpace.supply ν ρ w z`: the supply rate `s(w, z)` above.
* `StateSpace.pasMatrix G P ν ρ`: the matrix `M` above.
* `StateSpace.PassivityCert`, `StateSpace.PassivityCert.Valid` (decidable over `ℚ`).

## Main statements

* `PassivityCertQ.valid_iff`: the checker's certificate (over `Rat`, without Mathlib) is
  valid exactly when the model's is.
* `StateSpace.quadForm_pasMatrix`: `(x, w)ᵀ M (x, w) = V(x) − V(x⁺) + s(w, z)`.
* `StateSpace.PassivityCert.Valid.dissipation`: `V(x⁺) ≤ V(x) + s(w, z)`.
* `StateSpace.PassivityCert.Valid.supply_ge`: `−V(x[0]) ≤ Σ_{k<N} s(w[k], z[k])`.
* `StateSpace.PassivityCert.Valid.passive`: from rest,
  `ν Σ |w[k]|² + ρ Σ |z[k]|² ≤ 2 Σ w[k] · z[k]`.
* `StateSpace.PassivityCert.Valid.energy_nonneg`: from rest, with `ν, ρ ≥ 0`,
  `0 ≤ Σ w[k] · z[k]`.

## Implementation notes

`ν` and `ρ` may be any numbers: with `ν = ρ = 0` the certificate proves plain passivity,
positive values prove strict passivity, and negative values bound a shortage of passivity
(useful when a controller has an excess to spare). The certificate proves passivity for the
given storage `V`, not stability: a passive system with `ρ > 0` has a finite energy gain, at
most `2/ρ`, but a part of the state that `z` does not see may still grow. The
continuous-time version is `Englib.Control.Passivity.Continuous`.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

passivity, positive-real lemma, dissipation inequality, supply rate, storage function

## Summary

- Contents: passivity: a system that cannot create energy (force in, velocity out), with input and
  output excesses `ν`, `ρ`
- Results: `V(x⁺) ≤ V(x) + 2 w·z − ν|w|² − ρ|z|²`; from rest, **`0 ≤ Σ w · z`** for every input and
  horizon

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset

namespace Englib

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- The passivity **supply rate** `s(w, z) = 2 w · z − ν |w|² − ρ |z|²`: the power put in
(`w · z`, counted twice) minus the input and output excesses `ν` and `ρ`. -/
def supply (nu rho : K) (w z : ι → K) : K :=
  2 * (w ⬝ᵥ z) - nu * (w ⬝ᵥ w) - rho * (z ⬝ᵥ z)

/-- The passivity matrix of a square system `G` for `P`, `ν` and `ρ` (see the module
docstring). -/
def pasMatrix (G : StateSpace K σ ι ι) (P : Matrix σ σ K) (nu rho : K) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) K :=
  fromBlocks (P - G.Aᵀ * P * G.A - rho • (G.Cᵀ * G.C))
    (G.Cᵀ - G.Aᵀ * P * G.B - rho • (G.Cᵀ * G.D))
    (G.C - G.Bᵀ * P * G.A - rho • (G.Dᵀ * G.C))
    (G.D + G.Dᵀ - G.Bᵀ * P * G.B - nu • 1 - rho • (G.Dᵀ * G.D))

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
/-- The quadratic form of the passivity matrix is the energy balance of one step:
`(x, w)ᵀ M (x, w) = V(x) − V(A x + B w) + s(w, C x + D w)`. -/
theorem quadForm_pasMatrix (G : StateSpace K σ ι ι) (P : Matrix σ σ K) (nu rho : K)
    (x : σ → K) (w : ι → K) :
    quadForm (pasMatrix G P nu rho) (Sum.elim x w) =
      quadForm P x - quadForm P (G.step x w) + supply nu rho w (G.output x w) := by
  simp only [quadForm, pasMatrix, supply, step, output, fromBlocks_mulVec,
    sumElim_dotProduct_sumElim, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    ← mulVec_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, add_dotProduct,
    mulVec_add, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose]
  rw [dotProduct_comm (G.C *ᵥ x) w, dotProduct_comm (G.D *ᵥ w) w,
    dotProduct_comm (G.D *ᵥ w) (G.C *ᵥ x)]
  ring

/-- A passivity certificate: `P ≽ 0` and `M ≽ 0`, each with an `LDLᵀ` factorisation. -/
structure PassivityCert (σ ι K : Type) where
  /-- The storage matrix; `V(x) = xᵀ P x` is the stored energy. -/
  P : Matrix σ σ K
  /-- The input excess `ν` (`0` for plain passivity). -/
  nu : K
  /-- The output excess `ρ` (`0` for plain passivity). -/
  rho : K
  /-- Factor of `P`. -/
  L₀ : Matrix σ σ K
  /-- Diagonal for `P`. -/
  D₀ : σ → K
  /-- Factor of the passivity matrix `M`. -/
  L : Matrix (σ ⊕ ι) (σ ⊕ ι) K
  /-- Diagonal for `M`. -/
  D : σ ⊕ ι → K

namespace PassivityCert

/-- Validity of a passivity certificate for the square system `G`. -/
def Valid (G : StateSpace K σ ι ι) (c : PassivityCert σ ι K) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (pasMatrix G c.P c.nu c.rho) c.L c.D

instance (G : StateSpace K σ ι ι) (c : PassivityCert σ ι K) :
    Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

variable {G : StateSpace K σ ι ι} {c : PassivityCert σ ι K}

/-- **Dissipation inequality**: in one step, the stored energy grows by at most the supply:
`V(x⁺) ≤ V(x) + s(w, z)`. -/
theorem Valid.dissipation (h : c.Valid G) (x : σ → K) (w : ι → K) :
    quadForm c.P (G.step x w) ≤ quadForm c.P x + supply c.nu c.rho w (G.output x w) := by
  have := h.2.nonneg (Sum.elim x w)
  rw [quadForm_pasMatrix] at this
  linarith

/-- **Storage bound over any horizon**: along a trajectory from `x₀` driven by `w`,
`V(x[N]) ≤ V(x₀) + Σ_{k<N} s(w[k], z[k])`. -/
theorem Valid.storage_le (h : c.Valid G) (x₀ : σ → K) (w : ℕ → ι → K) (N : ℕ) :
    quadForm c.P (G.traj x₀ w N) ≤
      quadForm c.P x₀ + ∑ k ∈ range N, supply c.nu c.rho (w k) (G.outputs x₀ w k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, traj_succ]
    have := h.dissipation (G.traj x₀ w N) (w N)
    simp only [outputs] at ih ⊢
    linarith

/-- **The supply is bounded below by the initial energy**: for every input and horizon,
`−V(x₀) ≤ Σ_{k<N} s(w[k], z[k])`. -/
theorem Valid.supply_ge (h : c.Valid G) (x₀ : σ → K) (w : ℕ → ι → K) (N : ℕ) :
    -quadForm c.P x₀ ≤ ∑ k ∈ range N, supply c.nu c.rho (w k) (G.outputs x₀ w k) := by
  linarith [h.storage_le x₀ w N, h.1.nonneg (G.traj x₀ w N)]

/-- **Passivity with excesses**: starting at rest, every input `w` and horizon `N` give
`ν Σ_{k<N} |w[k]|² + ρ Σ_{k<N} |z[k]|² ≤ 2 Σ_{k<N} w[k] · z[k]`. -/
theorem Valid.passive (h : c.Valid G) (w : ℕ → ι → K) (N : ℕ) :
    c.nu * ∑ k ∈ range N, w k ⬝ᵥ w k +
        c.rho * ∑ k ∈ range N, G.outputs 0 w k ⬝ᵥ G.outputs 0 w k ≤
      2 * ∑ k ∈ range N, w k ⬝ᵥ G.outputs 0 w k := by
  have := h.supply_ge 0 w N
  simp only [supply, sum_sub_distrib, ← mul_sum] at this
  simp only [quadForm, mulVec_zero, dotProduct_zero, neg_zero] at this
  linarith

/-- **A passive system cannot create energy**: starting at rest, with excesses `ν, ρ ≥ 0`,
the energy supplied is never negative, `0 ≤ Σ_{k<N} w[k] · z[k]`. -/
theorem Valid.energy_nonneg (h : c.Valid G) (hnu : 0 ≤ c.nu) (hrho : 0 ≤ c.rho)
    (w : ℕ → ι → K) (N : ℕ) :
    0 ≤ ∑ k ∈ range N, w k ⬝ᵥ G.outputs 0 w k := by
  have := h.passive w N
  have h1 : 0 ≤ ∑ k ∈ range N, w k ⬝ᵥ w k :=
    sum_nonneg fun k _ => sum_nonneg fun i _ => mul_self_nonneg (w k i)
  have h2 : 0 ≤ ∑ k ∈ range N, G.outputs 0 w k ⬝ᵥ G.outputs 0 w k :=
    sum_nonneg fun k _ => sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith [mul_nonneg hnu h1, mul_nonneg hrho h2]

end PassivityCert

end StateSpace

/-! ### The checker's definitions are the model's -/

namespace PassivityCertQ

variable {n m : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : PassivityCertQ n m) : StateSpace.PassivityCert (Fin n) (Fin m) ℚ :=
  ⟨c.P, c.nu, c.rho, c.L₀, c.D₀, c.L, c.D⟩

/-- **The checker's passivity matrix is `StateSpace.pasMatrix`.** -/
theorem pasMatrix_eq (G : DLTIQ n m m) (P : Fin n → Fin n → ℚ) (nu rho : ℚ) :
    pasMatrix G P nu rho = MatQ.ofMat (StateSpace.pasMatrix G.toDLTI P nu rho) := by
  simp only [pasMatrix, MatQ.memo_eq, MatQ.mul_eq, MatQ.transpose_eq, MatQ.add_eq, MatQ.sub_eq,
    MatQ.smul_eq, MatQ.one_eq, MatQ.fromBlocks_eq]
  rfl

/-- **The checker's validity is the model's.** -/
theorem valid_iff {G : DLTIQ n m m} {c : PassivityCertQ n m} :
    c.Valid G ↔ c.toCert.Valid G.toDLTI := by
  simp only [Valid, StateSpace.PassivityCert.Valid, toCert, pasMatrix_eq, MatQ.psdCert_iff]

end PassivityCertQ

end Englib
