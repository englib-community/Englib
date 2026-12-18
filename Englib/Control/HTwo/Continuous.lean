/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.Matrix
public import Englib.Control.HTwo
public import Englib.Core.QuadForm.Deriv

/-!
# Performance certificates in continuous time: the `H₂` norm

The continuous-time companion of `Englib.Control.HTwo`. For `ẋ = A x + B w`, `z = C x`, an
impulse on input `j` puts the state at `B e_j` at time `0`; the system then moves freely,
`ẋ = A x`. The output energies `∫₀^∞ |z_j(t)|² dt`, added over the inputs, make the squared
`H₂` norm: also the average of `|z|²` when the inputs are independent white noises of unit
intensity.

An **`H₂` certificate** is a matrix `P ≽ 0` and a number `ν` such that

`−(AᵀP + PA) − CᵀC ≽ 0`   and   `trace(BᵀPB) ≤ ν`,

with `LDLᵀ` factorisations for both matrices, and `D = 0` (with a direct feedthrough, white
noise reaches `z` unfiltered and the continuous-time `H₂` norm is infinite).

## Main definitions

* `StateSpace.ctH2Matrix G P`: `−(AᵀP + PA) − CᵀC`.
* `StateSpace.CTH2Cert`, `StateSpace.CTH2Cert.Valid` (decidable over `ℚ`),
  `StateSpace.CTH2Cert.castRat`.

## Main statements

* `StateSpace.CTH2Cert.Valid.free_energy_le`: along a free motion `ẋ = A x`,
  `∫₀ᵀ |C x|² ≤ V(x(0))` for every `T ≥ 0`.
* `StateSpace.CTH2Cert.Valid.impulse_energy_le`: for the motions `x_j` that start at `B e_j`,
  `Σ_j ∫₀ᵀ |C x_j|² ≤ ν` for every `T ≥ 0`.
* `StateSpace.CTH2Cert.Valid.map_rat`: a certificate checked over `ℚ` holds over `ℝ`.

## Implementation notes

As in discrete time, the deterministic definition (impulse responses) is proved, not the
statement about white noise; `ν` bounds the squared norm from above.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

H2 norm, impulse response, output energy, observability Gramian, continuous time

## Summary

- Contents: the same in continuous time (`D = 0`)
- Results: `∫₀ᵀ |C x|² ≤ V(x(0))`; `Σ_j ∫₀ᵀ |z_j|² ≤ ν`

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset

namespace Englib

namespace StateSpace

variable {σ ι ο : Type} [Fintype σ] [Fintype ι] [Fintype ο] [DecidableEq σ] [DecidableEq ι]

/-- The continuous `H₂` matrix `−(AᵀP + PA) − CᵀC` of `G` for `P`. -/
def ctH2Matrix {K : Type} [Field K] (G : StateSpace K σ ι ο) (P : Matrix σ σ K) :
    Matrix σ σ K :=
  -(G.Aᵀ * P + P * G.A) - G.Cᵀ * G.C

omit [DecidableEq σ] [DecidableEq ι] in
/-- `xᵀ M x = −V̇ − |C x|²`, with `V̇ = (A x)ᵀ P x + xᵀ P (A x)` along `ẋ = A x`. -/
theorem quadForm_ctH2Matrix {K : Type} [Field K] (G : StateSpace K σ ι ο) (P : Matrix σ σ K)
    (x : σ → K) :
    quadForm (ctH2Matrix G P) x =
      -((G.A *ᵥ x) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (G.A *ᵥ x))) - (G.C *ᵥ x) ⬝ᵥ (G.C *ᵥ x) := by
  simp only [quadForm, ctH2Matrix, sub_mulVec, neg_mulVec, add_mulVec, dotProduct_sub,
    dotProduct_neg, dotProduct_add, ← mulVec_mulVec]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose]

/-- A continuous `H₂` certificate: `P ≽ 0`, `−(AᵀP + PA) − CᵀC ≽ 0` and a bound `ν`. -/
structure CTH2Cert (σ K : Type) where
  /-- The output-energy matrix; `V(x) = xᵀ P x`. -/
  P : Matrix σ σ K
  /-- The claimed bound on the squared `H₂` norm. -/
  nu : K
  /-- Factor of `P`. -/
  L₀ : Matrix σ σ K
  /-- Diagonal for `P`. -/
  D₀ : σ → K
  /-- Factor of `−(AᵀP + PA) − CᵀC`. -/
  L : Matrix σ σ K
  /-- Diagonal for `−(AᵀP + PA) − CᵀC`. -/
  D : σ → K

namespace CTH2Cert

/-- Validity of a continuous `H₂` certificate for `G` (which must have `D = 0`). -/
def Valid {K : Type} [Field K] [LinearOrder K] (G : StateSpace K σ ι ο) (c : CTH2Cert σ K) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (ctH2Matrix G c.P) c.L c.D ∧
    trace (G.Bᵀ * c.P * G.B) ≤ c.nu ∧ G.D = 0

instance {K : Type} [Field K] [LinearOrder K] (G : StateSpace K σ ι ο) (c : CTH2Cert σ K) :
    Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

/-- The certificate cast from `ℚ` to `ℝ`. -/
def castRat (c : CTH2Cert σ ℚ) : CTH2Cert σ ℝ :=
  ⟨c.P.map Rat.cast, c.nu, c.L₀.map Rat.cast, fun i => (c.D₀ i : ℝ), c.L.map Rat.cast,
    fun i => (c.D i : ℝ)⟩

omit [DecidableEq ι] in
/-- A certificate checked over `ℚ` is valid over `ℝ` after casting. -/
theorem Valid.map_rat {G : StateSpace ℚ σ ι ο} {c : CTH2Cert σ ℚ} (h : c.Valid G) :
    c.castRat.Valid G.castRat := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.map_rat (K := ℝ), ?_, ?_, ?_⟩
  · have := h2.map_rat (K := ℝ)
    convert this using 1
    · ext i j
      simp [ctH2Matrix, castRat, StateSpace.castRat, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.add_apply]
    · rfl
    · rfl
  · have : ((trace (G.Bᵀ * c.P * G.B) : ℚ) : ℝ) ≤ c.nu := by exact_mod_cast h3
    convert this using 1
    · simp [trace, castRat, StateSpace.castRat, Matrix.mul_apply]
    · rfl
  · simp [StateSpace.castRat, h4]

section Real

variable {G : ContLTI σ ι ο} {c : CTH2Cert σ ℝ}

omit [DecidableEq ι] in
/-- **Output energy of a free motion**: along `ẋ = A x`, `∫₀ᵀ |C x|² ≤ V(x(0))` for
`T ≥ 0`. -/
theorem Valid.free_energy_le (h : c.Valid G) {x : ℝ → σ → ℝ}
    (hx : ∀ t, HasDerivAt x (G.A *ᵥ x t) t) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (G.C *ᵥ x t) ⬝ᵥ (G.C *ᵥ x t) ≤ quadForm c.P (x 0) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hzc : Continuous fun t => G.C *ᵥ x t := continuous_const.matrix_mulVec hxc
  have hf := hzc.dotProduct hzc
  set g := fun r => quadForm c.P (x r) + ∫ t in (0 : ℝ)..r, (G.C *ᵥ x t) ⬝ᵥ (G.C *ᵥ x t)
  have hg : ∀ r, HasDerivAt g ((G.A *ᵥ x r) ⬝ᵥ (c.P *ᵥ x r) + x r ⬝ᵥ (c.P *ᵥ (G.A *ᵥ x r)) +
      (G.C *ᵥ x r) ⬝ᵥ (G.C *ᵥ x r)) r := fun r =>
    (hasDerivAt_quadForm c.P (hx r)).add (hf.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hanti : Antitone g :=
    antitone_of_hasDerivAt_nonpos hg fun r => by
      have := h.2.1.nonneg (x r)
      rw [quadForm_ctH2Matrix] at this
      simp only [Pi.zero_apply]
      linarith
  have := hanti hT
  simp only [g, intervalIntegral.integral_same, add_zero] at this
  linarith [h.1.nonneg (x T)]

/-- **`H₂` bound**: for the free motions `x_j` that start at `B e_j` (the responses to a unit
impulse on input `j`), `Σ_j ∫₀ᵀ |C x_j|² ≤ ν` for every `T ≥ 0`. -/
theorem Valid.impulse_energy_le (h : c.Valid G) {x : ι → ℝ → σ → ℝ}
    (hx : ∀ j t, HasDerivAt (x j) (G.A *ᵥ x j t) t) (h0 : ∀ j, x j 0 = G.B *ᵥ Pi.single j 1)
    {T : ℝ} (hT : 0 ≤ T) :
    ∑ j, ∫ t in (0 : ℝ)..T, (G.C *ᵥ x j t) ⬝ᵥ (G.C *ᵥ x j t) ≤ c.nu := by
  calc ∑ j, ∫ t in (0 : ℝ)..T, (G.C *ᵥ x j t) ⬝ᵥ (G.C *ᵥ x j t)
      ≤ ∑ j, quadForm c.P (G.B *ᵥ Pi.single j 1) :=
        sum_le_sum fun j _ => h0 j ▸ h.free_energy_le (hx j) hT
    _ = trace (G.Bᵀ * c.P * G.B) := by
        simp only [quadForm_mulVec_single, trace, Matrix.diag]
    _ ≤ c.nu := h.2.2.1

end Real

end CTH2Cert

end StateSpace

namespace H2CertQ

variable {n m p : ℕ}

/-- The certificate over `ℚ` with the same entries, as a continuous-time one. -/
def toCTCert (c : H2CertQ n) : StateSpace.CTH2Cert (Fin n) ℚ := ⟨c.P, c.nu, c.L₀, c.D₀, c.L, c.D⟩

/-- The checker's `ctH2Matrix` (over `ℚ`, in `Defs`, written by hand) is
`StateSpace.ctH2Matrix`. -/
theorem ctH2Matrix_eq (G : DLTIQ n m p) (P : Fin n → Fin n → ℚ) :
    ctH2Matrix G P = MatQ.ofMat (StateSpace.ctH2Matrix G.toDLTI P) := by
  simp only [ctH2Matrix, MatQ.mul_eq, MatQ.transpose_eq, MatQ.add_eq, MatQ.neg_eq, MatQ.sub_eq]
  rfl

/-- The checker's `CTValid` (over `ℚ`, in `Defs`, written by hand) is
`StateSpace.CTH2Cert.Valid`. -/
theorem CTValid_iff {G : DLTIQ n m p} {c : H2CertQ n} :
    c.CTValid G ↔ c.toCTCert.Valid G.toDLTI := by
  simp only [CTValid, StateSpace.CTH2Cert.Valid, toCTCert, ctH2Matrix_eq, MatQ.psdCert_iff,
    traceQ_eq, MatQ.mul_eq, MatQ.transpose_eq, MatQ.same_iff]
  rfl

end H2CertQ

end Englib
