/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.Matrix
public import Englib.Control.Passivity
public import Englib.Core.QuadForm.Deriv
public import Englib.Control.Passivity.Continuous.Defs

/-!
# Passivity certificates in continuous time: the positive-real lemma

The continuous-time companion of `Englib.Control.Passivity`. For `ẋ = A x + B w`,
`z = C x + D w` with as many outputs as inputs (`w` a force, `z` the matching velocity, so
that `w · z` is a power), passivity says that, starting at rest, the energy supplied is never
negative:

`0 ≤ ∫₀ᵀ w(t) · z(t) dt`   for every input and every horizon `T ≥ 0`.

With an input excess `ν` and an output excess `ρ`, the supply rate is
`s(w, z) = 2 w · z − ν |w|² − ρ |z|²` (`StateSpace.supply`). A **continuous passivity
certificate** is a matrix `P ≽ 0` and the numbers `ν`, `ρ` such that

`M = [[−(AᵀP + PA) − ρ CᵀC, Cᵀ − PB − ρ CᵀD], [C − BᵀP − ρ DᵀC, D + Dᵀ − ν I − ρ DᵀD]]`

is positive semidefinite (an `LDLᵀ` factorisation with a nonnegative diagonal). Then
`V(x) = xᵀ P x` (the stored energy) obeys the **dissipation inequality** `V̇ ≤ s(w, z)` at
every instant, and integrating it gives passivity.

## Main definitions

* `StateSpace.ctPasMatrix G P ν ρ`: the matrix `M` above.
* `StateSpace.CTPassivityCert`, `StateSpace.CTPassivityCert.Valid` (decidable over `ℚ`).

## Main statements

* `PassivityCertQ.validCT_iff`: the checker's certificate (over `Rat`, without Mathlib) is
  valid exactly when the model's is.
* `StateSpace.quadForm_ctPasMatrix`: `(x, w)ᵀ M (x, w) = −V̇ + s(w, z)`, where
  `V̇ = (A x + B w)ᵀ P x + xᵀ P (A x + B w)` is the derivative of `V` along the motion.
* `StateSpace.CTPassivityCert.Valid.dissipation`: `V̇ ≤ s(w, z)`.
* `StateSpace.CTPassivityCert.Valid.storage_le`: for any running supply `Es` (a function whose
  derivative is `s(w(t), z(t))`), `V(x(t)) ≤ V(x(r)) + Es(t) − Es(r)` for `r ≤ t`.
* `StateSpace.CTPassivityCert.Valid.supply_ge`: for a continuous input,
  `−V(x(0)) ≤ ∫₀ᵀ s(w, z)`.
* `StateSpace.CTPassivityCert.Valid.passive`: from rest,
  `ν ∫₀ᵀ |w|² + ρ ∫₀ᵀ |z|² ≤ 2 ∫₀ᵀ w · z`.
* `StateSpace.CTPassivityCert.Valid.energy_nonneg`: from rest, with `ν, ρ ≥ 0`,
  `0 ≤ ∫₀ᵀ w · z`.

## Implementation notes

The certificate is checked over `ℚ` and cast to `ℝ` (`Valid.map_rat`). As in discrete time,
`ν` and `ρ` may have any sign, and the certificate proves passivity, not stability. The
integral statements assume a continuous input; `storage_le` needs none, only a running supply
with the right derivative.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

passivity, positive-real lemma, dissipation inequality, supply rate, continuous time

## Summary

- Contents: the same in continuous time (the positive-real lemma)
- Results: `V̇ ≤ 2 w·z − ν|w|² − ρ|z|²`; from rest, `0 ≤ ∫₀ᵀ w · z` for every continuous input

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset

namespace Englib

namespace StateSpace

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The continuous-time passivity matrix of a square system `G` for `P`, `ν` and `ρ` (see the
module docstring). -/
def ctPasMatrix (G : StateSpace K σ ι ι) (P : Matrix σ σ K) (nu rho : K) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) K :=
  fromBlocks (-(G.Aᵀ * P + P * G.A) - rho • (G.Cᵀ * G.C))
    (G.Cᵀ - P * G.B - rho • (G.Cᵀ * G.D))
    (G.C - G.Bᵀ * P - rho • (G.Dᵀ * G.C))
    (G.D + G.Dᵀ - nu • 1 - rho • (G.Dᵀ * G.D))

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
/-- The quadratic form of the continuous passivity matrix is the instantaneous energy
balance: `(x, w)ᵀ M (x, w) = −V̇ + s(w, C x + D w)`, with
`V̇ = (A x + B w)ᵀ P x + xᵀ P (A x + B w)`. -/
theorem quadForm_ctPasMatrix (G : StateSpace K σ ι ι) (P : Matrix σ σ K) (nu rho : K)
    (x : σ → K) (w : ι → K) :
    quadForm (ctPasMatrix G P nu rho) (Sum.elim x w) =
      -(G.step x w ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ G.step x w)) +
        supply nu rho w (G.output x w) := by
  simp only [quadForm, ctPasMatrix, supply, step, output, fromBlocks_mulVec,
    sumElim_dotProduct_sumElim, add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec,
    ← mulVec_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
    add_dotProduct, mulVec_add, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose]
  rw [dotProduct_comm (G.C *ᵥ x) w, dotProduct_comm (G.D *ᵥ w) w,
    dotProduct_comm (G.D *ᵥ w) (G.C *ᵥ x)]
  ring

end Field

/-- A continuous-time passivity certificate: `P ≽ 0` and `M ≽ 0`, each with an `LDLᵀ`
factorisation. -/
structure CTPassivityCert (σ ι K : Type) where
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

namespace CTPassivityCert

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Validity of a continuous passivity certificate for the square system `G`. -/
def Valid (G : StateSpace K σ ι ι) (c : CTPassivityCert σ ι K) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (ctPasMatrix G c.P c.nu c.rho) c.L c.D

instance (G : StateSpace K σ ι ι) (c : CTPassivityCert σ ι K) :
    Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

/-- **Dissipation inequality** at one instant: `V̇ ≤ s(w, z)`. -/
theorem Valid.dissipation {G : StateSpace K σ ι ι} {c : CTPassivityCert σ ι K}
    (h : c.Valid G) (x : σ → K) (w : ι → K) :
    G.step x w ⬝ᵥ (c.P *ᵥ x) + x ⬝ᵥ (c.P *ᵥ G.step x w) ≤
      supply c.nu c.rho w (G.output x w) := by
  have := h.2.nonneg (Sum.elim x w)
  rw [quadForm_ctPasMatrix] at this
  linarith

end Field

/-- The certificate cast from `ℚ` to `ℝ`. -/
def castRat (c : CTPassivityCert σ ι ℚ) : CTPassivityCert σ ι ℝ :=
  ⟨c.P.map Rat.cast, c.nu, c.rho, c.L₀.map Rat.cast, fun i => (c.D₀ i : ℝ),
    c.L.map Rat.cast, fun i => (c.D i : ℝ)⟩

/-- A certificate checked over `ℚ` is valid over `ℝ` after casting. -/
theorem Valid.map_rat {G : StateSpace ℚ σ ι ι} {c : CTPassivityCert σ ι ℚ}
    (h : c.Valid G) : c.castRat.Valid G.castRat := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.map_rat (K := ℝ), ?_⟩
  have := h2.map_rat (K := ℝ)
  convert this using 1
  · ext (i | i) (j | j) <;>
      simp [ctPasMatrix, CTPassivityCert.castRat, StateSpace.castRat, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  · rfl
  · rfl

section Real

variable {G : ContLTI σ ι ι} {c : CTPassivityCert σ ι ℝ}

/-- **Running energy balance**: along a motion `ẋ = A x + B w`, for any function `Es` whose
derivative is the supply `s(w(t), z(t))`, and `r ≤ t`, `V(x(t)) ≤ V(x(r)) + Es(t) − Es(r)`. -/
theorem Valid.storage_le (h : c.Valid G) {w : ℝ → ι → ℝ} {x : ℝ → σ → ℝ}
    (hx : G.IsSolution w x) {Es : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt Es (supply c.nu c.rho (w t) (G.output (x t) (w t))) t)
    {r t : ℝ} (hrt : r ≤ t) :
    quadForm c.P (x t) ≤ quadForm c.P (x r) + (Es t - Es r) := by
  set g := fun u => quadForm c.P (x u) - Es u
  have hg : ∀ u, HasDerivAt g (G.step (x u) (w u) ⬝ᵥ (c.P *ᵥ x u) +
      x u ⬝ᵥ (c.P *ᵥ G.step (x u) (w u)) -
      supply c.nu c.rho (w u) (G.output (x u) (w u))) u := fun u =>
    (hasDerivAt_quadForm c.P (hx u)).sub (hs u)
  have hanti : Antitone g :=
    antitone_of_hasDerivAt_nonpos hg fun u => by
      have := h.dissipation (x u) (w u)
      simp only [Pi.zero_apply]
      linarith
  have := hanti hrt
  simp only [g] at this
  linarith

/-- **The supply is bounded below by the initial energy**, for a continuous input:
`−V(x(0)) ≤ ∫₀ᵀ s(w, z)` for `T ≥ 0`. -/
theorem Valid.supply_ge (h : c.Valid G) {w : ℝ → ι → ℝ} (hwc : Continuous w)
    {x : ℝ → σ → ℝ} (hx : G.IsSolution w x) {T : ℝ} (hT : 0 ≤ T) :
    -quadForm c.P (x 0) ≤
      ∫ t in (0 : ℝ)..T, supply c.nu c.rho (w t) (G.output (x t) (w t)) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hzc : Continuous fun t => G.output (x t) (w t) := by
    simp only [output]
    exact (continuous_const.matrix_mulVec hxc).add (continuous_const.matrix_mulVec hwc)
  have hsc : Continuous fun t => supply c.nu c.rho (w t) (G.output (x t) (w t)) := by
    simp only [supply]
    fun_prop
  have := h.storage_le hx
    (Es := fun t => ∫ u in (0 : ℝ)..t, supply c.nu c.rho (w u) (G.output (x u) (w u)))
    (fun t => (hsc.integral_hasStrictDerivAt 0 t).hasDerivAt) hT
  simp only [intervalIntegral.integral_same, sub_zero] at this
  linarith [h.1.nonneg (x T)]

/-- **Passivity with excesses**: starting at rest, every continuous input `w` and horizon
`T ≥ 0` give `ν ∫₀ᵀ |w|² + ρ ∫₀ᵀ |z|² ≤ 2 ∫₀ᵀ w · z`. -/
theorem Valid.passive (h : c.Valid G) {w : ℝ → ι → ℝ} (hwc : Continuous w)
    {x : ℝ → σ → ℝ} (hx : G.IsSolution w x) (h0 : x 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    c.nu * (∫ t in (0 : ℝ)..T, w t ⬝ᵥ w t) +
        c.rho * ∫ t in (0 : ℝ)..T, G.output (x t) (w t) ⬝ᵥ G.output (x t) (w t) ≤
      2 * ∫ t in (0 : ℝ)..T, w t ⬝ᵥ G.output (x t) (w t) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hzc : Continuous fun t => G.output (x t) (w t) := by
    simp only [output]
    exact (continuous_const.matrix_mulVec hxc).add (continuous_const.matrix_mulVec hwc)
  have hwz := (hwc.dotProduct hzc).intervalIntegrable (μ := MeasureTheory.volume) 0 T
  have hww := (hwc.dotProduct hwc).intervalIntegrable (μ := MeasureTheory.volume) 0 T
  have hzz := (hzc.dotProduct hzc).intervalIntegrable (μ := MeasureTheory.volume) 0 T
  have := h.supply_ge hwc hx hT
  simp only [supply] at this
  rw [intervalIntegral.integral_sub ((hwz.const_mul 2).sub (hww.const_mul _))
      (hzz.const_mul _), intervalIntegral.integral_sub (hwz.const_mul 2) (hww.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at this
  simp only [h0, quadForm, mulVec_zero, dotProduct_zero, neg_zero] at this
  linarith

/-- **A passive system cannot create energy**: starting at rest, with excesses `ν, ρ ≥ 0`,
every continuous input `w` and horizon `T ≥ 0` give `0 ≤ ∫₀ᵀ w · z`. -/
theorem Valid.energy_nonneg (h : c.Valid G) (hnu : 0 ≤ c.nu) (hrho : 0 ≤ c.rho)
    {w : ℝ → ι → ℝ} (hwc : Continuous w) {x : ℝ → σ → ℝ} (hx : G.IsSolution w x)
    (h0 : x 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ∫ t in (0 : ℝ)..T, w t ⬝ᵥ G.output (x t) (w t) := by
  have := h.passive hwc hx h0 hT
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..T, w t ⬝ᵥ w t :=
    intervalIntegral.integral_nonneg hT fun t _ =>
      sum_nonneg fun i _ => mul_self_nonneg (w t i)
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..T, G.output (x t) (w t) ⬝ᵥ G.output (x t) (w t) :=
    intervalIntegral.integral_nonneg hT fun t _ => sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith [mul_nonneg hnu h1, mul_nonneg hrho h2]

end Real

end CTPassivityCert

end StateSpace

/-! ### The checker's definitions are the model's -/

namespace PassivityCertQ

variable {n m : ℕ}

/-- The continuous-time certificate over `ℚ` with the same entries. -/
def toCTCert (c : PassivityCertQ n m) : StateSpace.CTPassivityCert (Fin n) (Fin m) ℚ :=
  ⟨c.P, c.nu, c.rho, c.L₀, c.D₀, c.L, c.D⟩

/-- **The checker's continuous-time passivity matrix is `StateSpace.ctPasMatrix`.** -/
theorem ctPasMatrix_eq (G : DLTIQ n m m) (P : Fin n → Fin n → ℚ) (nu rho : ℚ) :
    ctPasMatrix G P nu rho = MatQ.ofMat (StateSpace.ctPasMatrix G.toDLTI P nu rho) := by
  simp only [ctPasMatrix, MatQ.mul_eq, MatQ.transpose_eq, MatQ.add_eq, MatQ.sub_eq,
    MatQ.neg_eq, MatQ.smul_eq, MatQ.one_eq, MatQ.fromBlocks_eq]
  rfl

/-- **The checker's validity is the model's.** -/
theorem validCT_iff {G : DLTIQ n m m} {c : PassivityCertQ n m} :
    c.ValidCT G ↔ c.toCTCert.Valid G.toDLTI := by
  simp only [ValidCT, StateSpace.CTPassivityCert.Valid, toCTCert, ctPasMatrix_eq,
    MatQ.psdCert_iff]

end PassivityCertQ

end Englib
