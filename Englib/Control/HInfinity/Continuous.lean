/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.HInfinity.Continuous.Defs
public import Englib.Control.HInfinity
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.Matrix
public import Englib.Core.Dynamics.StateSpace
public import Englib.Core.QuadForm.Deriv

/-!
# Performance certificates in continuous time: the bounded-real lemma

The continuous-time companion of `Englib.Control.HInfinity`. For `ẋ = A x + B w`,
`z = C x + D w` (a disturbance `w`, an output `z` that should stay small), the **energy gain**
`γ` bounds the output energy by the input energy:

`∫₀ᵀ |z(t)|² dt ≤ γ² ∫₀ᵀ |w(t)|² dt`   (starting at rest),

for every disturbance and every horizon `T`. The smallest such `γ` is the `H∞` norm, the peak
of the frequency response `|C (iω − A)⁻¹ B + D|`.

A **continuous bounded-real certificate** is a matrix `P ≽ 0` and a number `γ²` such that

`M = [[−(AᵀP + PA) − CᵀC, −(PB + CᵀD)], [−(BᵀP + DᵀC), γ² I − DᵀD]]`

is positive semidefinite (an `LDLᵀ` factorisation with a nonnegative diagonal). Then
`V(x) = xᵀ P x` obeys the **dissipation inequality** `V̇ + |z|² ≤ γ² |w|²` at every instant,
and integrating it gives the gain.

## Main definitions

* `StateSpace.ctBrMatrix G P γ²`: the matrix `M` above.
* `StateSpace.CTBoundedRealCert`, `StateSpace.CTBoundedRealCert.Valid` (decidable over `ℚ`).

## Main statements

* `StateSpace.quadForm_ctBrMatrix`: `(x, w)ᵀ M (x, w) = −V̇ + γ² |w|² − |z|²`, where
  `V̇ = (A x + B w)ᵀ P x + xᵀ P (A x + B w)` is the derivative of `V` along the motion.
* `StateSpace.CTBoundedRealCert.Valid.dissipation`: `V̇ + |z|² ≤ γ² |w|²`.
* `StateSpace.CTBoundedRealCert.Valid.storage_le`: for any running energies `Ez`, `Ew`
  (functions whose derivatives are `|z|²` and `|w|²`),
  `V(x(t)) + Ez(t) − Ez(s) ≤ V(x(s)) + γ² (Ew(t) − Ew(s))` for `s ≤ t`.
* `StateSpace.CTBoundedRealCert.Valid.energy_le`: for a continuous disturbance,
  `∫₀ᵀ |z|² ≤ V(x(0)) + γ² ∫₀ᵀ |w|²`.
* `StateSpace.CTBoundedRealCert.Valid.gain_le`: from rest, `∫₀ᵀ |z|² ≤ γ² ∫₀ᵀ |w|²`.

## Implementation notes

The certificate is checked over `ℚ` and cast to `ℝ` (`Valid.map_rat`). As in discrete time it
proves an upper bound on the gain, not the exact `H∞` norm, and by itself not stability. The
integral statements assume a continuous disturbance; `storage_le` needs none, only running
energies with the right derivatives.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

H-infinity, bounded-real lemma, dissipation inequality, energy gain, continuous time

## Summary

- Contents: the same in continuous time, `ẋ = A x + B w`
- Results: `V̇ + |z|² ≤ γ² |w|²`; from rest, `∫₀ᵀ |z|² ≤ γ² ∫₀ᵀ |w|²` for every continuous
  disturbance

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset

namespace Englib

namespace StateSpace

variable {σ ι ο : Type} [Fintype σ] [Fintype ι] [Fintype ο] [DecidableEq σ] [DecidableEq ι]

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The continuous-time bounded-real matrix of `G` for `P` and `γ²` (see the module
docstring). -/
def ctBrMatrix (G : StateSpace K σ ι ο) (P : Matrix σ σ K) (g2 : K) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) K :=
  fromBlocks (-(G.Aᵀ * P + P * G.A) - G.Cᵀ * G.C) (-(P * G.B + G.Cᵀ * G.D))
    (-(G.Bᵀ * P + G.Dᵀ * G.C)) (g2 • 1 - G.Dᵀ * G.D)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
/-- The quadratic form of the continuous bounded-real matrix is the instantaneous energy
balance: `(x, w)ᵀ M (x, w) = −V̇ + γ² |w|² − |C x + D w|²`, with
`V̇ = (A x + B w)ᵀ P x + xᵀ P (A x + B w)`. -/
theorem quadForm_ctBrMatrix (G : StateSpace K σ ι ο) (P : Matrix σ σ K) (g2 : K)
    (x : σ → K) (w : ι → K) :
    quadForm (ctBrMatrix G P g2) (Sum.elim x w) =
      -(G.step x w ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ G.step x w)) + g2 * (w ⬝ᵥ w) -
        G.output x w ⬝ᵥ G.output x w := by
  simp only [quadForm, ctBrMatrix, step, output, fromBlocks_mulVec,
    sumElim_dotProduct_sumElim, add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec,
    ← mulVec_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
    add_dotProduct, mulVec_add, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose]
  ring

end Field

/-- A continuous-time bounded-real certificate: `P ≽ 0` and `M ≽ 0`, each with an `LDLᵀ`
factorisation. -/
structure CTBoundedRealCert (σ ι K : Type) where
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

namespace CTBoundedRealCert

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Validity of a continuous bounded-real certificate for `G`. -/
def Valid (G : StateSpace K σ ι ο) (c : CTBoundedRealCert σ ι K) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (ctBrMatrix G c.P c.gamma2) c.L c.D

instance (G : StateSpace K σ ι ο) (c : CTBoundedRealCert σ ι K) :
    Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

/-- **Dissipation inequality** at one instant: `V̇ + |z|² ≤ γ² |w|²`. -/
theorem Valid.dissipation {G : StateSpace K σ ι ο} {c : CTBoundedRealCert σ ι K}
    (h : c.Valid G) (x : σ → K) (w : ι → K) :
    G.step x w ⬝ᵥ (c.P *ᵥ x) + x ⬝ᵥ (c.P *ᵥ G.step x w) + G.output x w ⬝ᵥ G.output x w ≤
      c.gamma2 * (w ⬝ᵥ w) := by
  have := h.2.nonneg (Sum.elim x w)
  rw [quadForm_ctBrMatrix] at this
  linarith

end Field

/-- The certificate cast from `ℚ` to `ℝ`. -/
def castRat (c : CTBoundedRealCert σ ι ℚ) : CTBoundedRealCert σ ι ℝ :=
  ⟨c.P.map Rat.cast, c.gamma2, c.L₀.map Rat.cast, fun i => (c.D₀ i : ℝ), c.L.map Rat.cast,
    fun i => (c.D i : ℝ)⟩

/-- A certificate checked over `ℚ` is valid over `ℝ` after casting. -/
theorem Valid.map_rat {G : StateSpace ℚ σ ι ο} {c : CTBoundedRealCert σ ι ℚ}
    (h : c.Valid G) : c.castRat.Valid G.castRat := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.map_rat (K := ℝ), ?_⟩
  have := h2.map_rat (K := ℝ)
  convert this using 1
  · ext (i | i) (j | j) <;>
      simp [ctBrMatrix, CTBoundedRealCert.castRat, StateSpace.castRat, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  · rfl
  · rfl

section Real

variable {G : ContLTI σ ι ο} {c : CTBoundedRealCert σ ι ℝ}

/-- **Running energy balance**: along a motion `ẋ = A x + B w`, for any functions `Ez`, `Ew`
whose derivatives are `|z(t)|²` and `|w(t)|²`, and `s ≤ t`,
`V(x(t)) + (Ez(t) − Ez(s)) ≤ V(x(s)) + γ² (Ew(t) − Ew(s))`. -/
theorem Valid.storage_le (h : c.Valid G) {w : ℝ → ι → ℝ} {x : ℝ → σ → ℝ}
    (hx : G.IsSolution w x) {Ez Ew : ℝ → ℝ}
    (hz : ∀ t, HasDerivAt Ez (G.output (x t) (w t) ⬝ᵥ G.output (x t) (w t)) t)
    (hw : ∀ t, HasDerivAt Ew (w t ⬝ᵥ w t) t) {s t : ℝ} (hst : s ≤ t) :
    quadForm c.P (x t) + (Ez t - Ez s) ≤ quadForm c.P (x s) + c.gamma2 * (Ew t - Ew s) := by
  set g := fun r => quadForm c.P (x r) + Ez r - c.gamma2 * Ew r
  have hg : ∀ r, HasDerivAt g (G.step (x r) (w r) ⬝ᵥ (c.P *ᵥ x r) +
      x r ⬝ᵥ (c.P *ᵥ G.step (x r) (w r)) + G.output (x r) (w r) ⬝ᵥ G.output (x r) (w r) -
      c.gamma2 * (w r ⬝ᵥ w r)) r := fun r =>
    ((hasDerivAt_quadForm c.P (hx r)).add (hz r)).sub ((hw r).const_mul c.gamma2)
  have hanti : Antitone g :=
    antitone_of_hasDerivAt_nonpos hg fun r => by
      have := h.dissipation (x r) (w r)
      simp only [Pi.zero_apply]
      linarith
  have := hanti hst
  simp only [g] at this
  linarith

/-- **Energy bound over any horizon** for a continuous disturbance:
`∫₀ᵀ |z|² ≤ V(x(0)) + γ² ∫₀ᵀ |w|²` for `T ≥ 0`. -/
theorem Valid.energy_le (h : c.Valid G) {w : ℝ → ι → ℝ} (hwc : Continuous w)
    {x : ℝ → σ → ℝ} (hx : G.IsSolution w x) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, G.output (x t) (w t) ⬝ᵥ G.output (x t) (w t) ≤
      quadForm c.P (x 0) + c.gamma2 * ∫ t in (0 : ℝ)..T, w t ⬝ᵥ w t := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hzc : Continuous fun t => G.output (x t) (w t) := by
    simp only [output]
    exact (continuous_const.matrix_mulVec hxc).add (continuous_const.matrix_mulVec hwc)
  have hf := hzc.dotProduct hzc
  have hg := hwc.dotProduct hwc
  have := h.storage_le hx (Ez := fun t => ∫ r in (0 : ℝ)..t, G.output (x r) (w r) ⬝ᵥ
      G.output (x r) (w r)) (Ew := fun t => ∫ r in (0 : ℝ)..t, w r ⬝ᵥ w r)
    (fun t => (hf.integral_hasStrictDerivAt 0 t).hasDerivAt)
    (fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt) hT
  simp only [intervalIntegral.integral_same, sub_zero] at this
  linarith [h.1.nonneg (x T)]

/-- **Energy gain at most `γ`**: starting at rest, every continuous disturbance `w` and every
horizon `T ≥ 0` give `∫₀ᵀ |z|² ≤ γ² ∫₀ᵀ |w|²`. -/
theorem Valid.gain_le (h : c.Valid G) {w : ℝ → ι → ℝ} (hwc : Continuous w)
    {x : ℝ → σ → ℝ} (hx : G.IsSolution w x) (h0 : x 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, G.output (x t) (w t) ⬝ᵥ G.output (x t) (w t) ≤
      c.gamma2 * ∫ t in (0 : ℝ)..T, w t ⬝ᵥ w t := by
  simpa [h0, quadForm] using h.energy_le hwc hx hT

end Real

end CTBoundedRealCert

end StateSpace

namespace BoundedRealCertQ

variable {n m p : ℕ}

/-- The certificate over `ℚ` with the same entries, as a continuous-time one. -/
def toCTCert (c : BoundedRealCertQ n m) : StateSpace.CTBoundedRealCert (Fin n) (Fin m) ℚ :=
  ⟨c.P, c.gamma2, c.L₀, c.D₀, c.L, c.D⟩

/-- The checker's `ctBrMatrix` (over `ℚ`, in `Defs`, written by hand) is
`StateSpace.ctBrMatrix`. -/
theorem ctBrMatrix_eq (G : DLTIQ n m p) (P : Fin n → Fin n → ℚ) (g2 : ℚ) :
    ctBrMatrix G P g2 = MatQ.ofMat (StateSpace.ctBrMatrix G.toDLTI P g2) := by
  simp only [ctBrMatrix, MatQ.mul_eq, MatQ.transpose_eq, MatQ.add_eq, MatQ.sub_eq,
    MatQ.neg_eq, MatQ.smul_eq, MatQ.one_eq, MatQ.fromBlocks_eq]
  rfl

/-- The checker's `CTValid` (over `ℚ`, in `Defs`, written by hand) is
`StateSpace.CTBoundedRealCert.Valid`. -/
theorem CTValid_iff {G : DLTIQ n m p} {c : BoundedRealCertQ n m} :
    c.CTValid G ↔ c.toCTCert.Valid G.toDLTI := by
  simp only [CTValid, StateSpace.CTBoundedRealCert.Valid, toCTCert, ctBrMatrix_eq,
    MatQ.psdCert_iff]

end BoundedRealCertQ

end Englib
