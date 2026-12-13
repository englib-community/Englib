/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Englib.Core.Dynamics.StateSpace

/-!
# Interconnections: series, parallel and static output feedback

Signal dimensions are matched **at the type level**: in `series G₁ G₂` the
input index of `G₂` *is* the output index of `G₁`, so connecting a 3-output
block into a 2-input block does not typecheck.

## Main definitions

* `StateSpace.series`, `StateSpace.parallel`, `StateSpace.outputFeedback`:
  state-space realisations of the interconnections.
* `StateSpace.WellPosed`: the feedback loop has no algebraic loop.
* `StateSpace.outputFeedbackWith`: output feedback around any plant, also with `D ≠ 0`, given
  the inverse `M` of `1 - D K`.
* `StateSpace.feedback`: a plant and a controller (both with state) in a feedback loop.

## Main statements

* `series_step`, `series_output`, `parallel_step`, `parallel_output`,
  `outputFeedback_step`, `outputFeedback_output`: each realisation agrees
  with the block-diagram semantics.
* `wellPosed_of_D_eq_zero`: strictly proper plants give well-posed loops.
* `outputFeedbackWith_output`, `outputFeedbackWith_unique`, `outputFeedbackWith_step`: with
  `D ≠ 0` the output appears on both sides of the loop equation `y = C x + D (K y + v)`; when
  `(1 - D K) M = 1`, the closed loop gives its only solution, and steps the plant with it.
* `feedback_loop`, `feedback_unique`, `feedback_step`, `feedback_output`: a plant and a
  controller in a loop (`u = y₂ + v`, the controller reads the plant's output). Given the
  inverse `N` of `1 - D₂ D₁`, the input `feedbackInput` is the loop equation's only solution,
  and the combined system steps both systems with it and outputs the plant's output.
* `wellPosed_of_mul_eq_one`, `outputFeedbackWith_zero`: such an `M` makes the loop well posed,
  and with `D = 0`, `M = 1` the closed loop is `outputFeedback`.

## Implementation notes

`outputFeedbackWith` takes the inverse `M` as data instead of computing it: a certificate can
supply it, the check `(1 - D K) M = 1` is exact arithmetic, and the matrices stay computable
(`decide` works on them). Mathlib's matrix inverse would not be.

## Tags

interconnection, series, parallel, feedback, block diagram

## Summary

- Contents: series, parallel, output feedback, a plant and a controller in a loop (also when outputs
  read inputs directly, `D ≠ 0`)
- Results: realisations agree with block-diagram semantics; with `D ≠ 0` the loop has **exactly
  one** solution

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix

namespace Englib

namespace StateSpace

variable {R : Type} [CommRing R]
variable {σ σ₁ σ₂ ι ο ο₁ ο₂ : Type} [Fintype σ] [Fintype σ₁] [Fintype σ₂] [Fintype ι]
  [Fintype ο₁]

/-- Series (cascade) connection `u → G₁ → G₂ → y`; the state is `σ₁ ⊕ σ₂`. -/
def series (G₁ : StateSpace R σ₁ ι ο₁) (G₂ : StateSpace R σ₂ ο₁ ο₂) :
    StateSpace R (σ₁ ⊕ σ₂) ι ο₂ where
  A := fromBlocks G₁.A 0 (G₂.B * G₁.C) G₂.A
  B := fromRows G₁.B (G₂.B * G₁.D)
  C := fromCols (G₂.D * G₁.C) G₂.C
  D := G₂.D * G₁.D

/-- The series realisation steps each subsystem, feeding `G₁`'s output to `G₂`. -/
theorem series_step (G₁ : StateSpace R σ₁ ι ο₁) (G₂ : StateSpace R σ₂ ο₁ ο₂)
    (x₁ : σ₁ → R) (x₂ : σ₂ → R) (u : ι → R) :
    (series G₁ G₂).step (Sum.elim x₁ x₂) u =
      Sum.elim (G₁.step x₁ u) (G₂.step x₂ (G₁.output x₁ u)) := by
  funext i
  cases i
  · simp [series, step, fromBlocks_mulVec, fromRows_mulVec]
  · simp [series, step, output, fromBlocks_mulVec, fromRows_mulVec, mulVec_add,
      mulVec_mulVec]
    abel

/-- The series output is `G₂`'s output driven by `G₁`'s output. -/
theorem series_output (G₁ : StateSpace R σ₁ ι ο₁) (G₂ : StateSpace R σ₂ ο₁ ο₂)
    (x₁ : σ₁ → R) (x₂ : σ₂ → R) (u : ι → R) :
    (series G₁ G₂).output (Sum.elim x₁ x₂) u = G₂.output x₂ (G₁.output x₁ u) := by
  simp [series, output, fromCols_mulVec, mulVec_add, mulVec_mulVec]
  abel

/-- Parallel connection: same input to both, outputs summed. -/
def parallel (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ι ο) :
    StateSpace R (σ₁ ⊕ σ₂) ι ο where
  A := fromBlocks G₁.A 0 0 G₂.A
  B := fromRows G₁.B G₂.B
  C := fromCols G₁.C G₂.C
  D := G₁.D + G₂.D

/-- The parallel realisation steps both subsystems independently. -/
theorem parallel_step (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ι ο)
    (x₁ : σ₁ → R) (x₂ : σ₂ → R) (u : ι → R) :
    (parallel G₁ G₂).step (Sum.elim x₁ x₂) u = Sum.elim (G₁.step x₁ u) (G₂.step x₂ u) := by
  funext i
  cases i <;> simp [parallel, step, fromBlocks_mulVec, fromRows_mulVec]

/-- The parallel output is the sum of the outputs. -/
theorem parallel_output (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ι ο)
    (x₁ : σ₁ → R) (x₂ : σ₂ → R) (u : ι → R) :
    (parallel G₁ G₂).output (Sum.elim x₁ x₂) u = G₁.output x₁ u + G₂.output x₂ u := by
  simp [parallel, output, fromCols_mulVec, add_mulVec]
  abel

variable [Fintype ο]

/-- The output-feedback loop `u = K y + v` is well posed (no singular
algebraic loop) when `1 - D K` is invertible. Strictly proper plants
(`D = 0`) are always well posed (`wellPosed_of_D_eq_zero`). -/
def WellPosed [DecidableEq ο] (G : StateSpace R σ ι ο) (K : Matrix ι ο R) : Prop :=
  IsUnit (1 - G.D * K)

theorem wellPosed_of_D_eq_zero [DecidableEq ο] (G : StateSpace R σ ι ο) (K : Matrix ι ο R)
    (hD : G.D = 0) : G.WellPosed K := by
  simp [WellPosed, hD]

/-- Static output feedback `u = K y + v` around a strictly proper plant
(the realisation below is correct when `G.D = 0`, see `outputFeedback_output`).
Closed-loop state matrix: `A + B K C`. -/
def outputFeedback (G : StateSpace R σ ι ο) (K : Matrix ι ο R) : StateSpace R σ ι ο where
  A := G.A + G.B * K * G.C
  B := G.B
  C := G.C
  D := 0

/-- The closed loop steps the plant with input `K (C x) + v`. -/
theorem outputFeedback_step (G : StateSpace R σ ι ο) (K : Matrix ι ο R)
    (x : σ → R) (v : ι → R) :
    (G.outputFeedback K).step x v = G.step x (K *ᵥ (G.C *ᵥ x) + v) := by
  simp [outputFeedback, step, add_mulVec, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- For a strictly proper plant, the closed-loop output equals the plant output
under the feedback input, i.e. the loop equation `u = K y + v` holds. -/
theorem outputFeedback_output (G : StateSpace R σ ι ο) (K : Matrix ι ο R) (hD : G.D = 0)
    (x : σ → R) (v : ι → R) :
    (G.outputFeedback K).output x v = G.output x (K *ᵥ G.output x 0 + v) := by
  simp [outputFeedback, output, hD]

/-- Output feedback `u = K y + v` around any plant, also one with a direct term `D ≠ 0`.
`M` must be the inverse of `1 - D K` (hypothesis `(1 - D K) M = 1` in the theorems); then the
output is `y = M (C x + D v)` and the closed loop is
`A + B K M C`, `B + B K M D`, `M C`, `M D`. -/
def outputFeedbackWith (G : StateSpace R σ ι ο) (K : Matrix ι ο R)
    (M : Matrix ο ο R) : StateSpace R σ ι ο where
  A := G.A + G.B * K * M * G.C
  B := G.B + G.B * K * M * G.D
  C := M * G.C
  D := M * G.D

variable [DecidableEq ο]

/-- The closed-loop output solves the loop equation: it is the plant's output when the plant's
input is `K y + v`, with `y` that same closed-loop output. Needs `(1 - D K) M = 1`. -/
theorem outputFeedbackWith_output (G : StateSpace R σ ι ο) (K : Matrix ι ο R)
    (M : Matrix ο ο R) (hM : (1 - G.D * K) * M = 1) (x : σ → R) (v : ι → R) :
    (G.outputFeedbackWith K M).output x v =
      G.output x (K *ᵥ (G.outputFeedbackWith K M).output x v + v) := by
  have hy : (G.outputFeedbackWith K M).output x v = M *ᵥ (G.C *ᵥ x + G.D *ᵥ v) := by
    simp [outputFeedbackWith, output, mulVec_add, mulVec_mulVec]
  -- `(1 - D K) M = 1` says `M w = w + D K M w` for every vector `w`
  have hw : ∀ w, M *ᵥ w = w + G.D *ᵥ (K *ᵥ (M *ᵥ w)) := fun w => by
    have h := congrArg (· *ᵥ w) hM
    simp only [Matrix.sub_mul, one_mul, sub_mulVec, one_mulVec, ← mulVec_mulVec] at h
    exact eq_add_of_sub_eq h
  rw [hy]
  conv_lhs => rw [hw]
  simp only [output, mulVec_add]
  abel

/-- The loop equation has no other solution: any `y` with `y = C x + D (K y + v)` is the
closed-loop output. Needs `(1 - D K) M = 1`. -/
theorem outputFeedbackWith_unique (G : StateSpace R σ ι ο) (K : Matrix ι ο R)
    (M : Matrix ο ο R) (hM : (1 - G.D * K) * M = 1) (x : σ → R) (v : ι → R) (y : ο → R)
    (hy : y = G.output x (K *ᵥ y + v)) : y = (G.outputFeedbackWith K M).output x v := by
  have hM' : M * (1 - G.D * K) = 1 := mul_eq_one_comm.mp hM
  have h : (1 - G.D * K) *ᵥ y = G.C *ᵥ x + G.D *ᵥ v := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec]
    nth_rewrite 1 [hy]
    simp only [output, mulVec_add]
    abel
  calc y = (M * (1 - G.D * K)) *ᵥ y := by rw [hM', one_mulVec]
    _ = M *ᵥ (G.C *ᵥ x + G.D *ᵥ v) := by rw [← mulVec_mulVec, h]
    _ = (G.outputFeedbackWith K M).output x v := by
      simp [outputFeedbackWith, output, mulVec_add, mulVec_mulVec]

omit [DecidableEq ο] in
/-- The closed loop steps the plant with the input `K y + v`, where `y` is the closed-loop
output. This holds for any `M`; the loop equation itself needs `(1 - D K) M = 1`. -/
theorem outputFeedbackWith_step (G : StateSpace R σ ι ο) (K : Matrix ι ο R)
    (M : Matrix ο ο R) (x : σ → R) (v : ι → R) :
    (G.outputFeedbackWith K M).step x v =
      G.step x (K *ᵥ (G.outputFeedbackWith K M).output x v + v) := by
  simp only [outputFeedbackWith, step, output, add_mulVec, mulVec_add, mulVec_mulVec,
    Matrix.mul_assoc]
  abel

/-- An inverse of `1 - D K` makes the loop well posed. -/
theorem wellPosed_of_mul_eq_one (G : StateSpace R σ ι ο) (K : Matrix ι ο R)
    (M : Matrix ο ο R) (hM : (1 - G.D * K) * M = 1) : G.WellPosed K :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hM)

/-- With no direct term (`D = 0`), `M = 1` is the inverse, and the closed loop is
`outputFeedback`. -/
theorem outputFeedbackWith_zero (G : StateSpace R σ ι ο) (K : Matrix ι ο R) (hD : G.D = 0) :
    G.outputFeedbackWith K 1 = G.outputFeedback K := by
  simp [outputFeedbackWith, outputFeedback, hD]

section Loop

variable {σ₁ σ₂ ι ο : Type} [Fintype σ₁] [Fintype σ₂] [Fintype ι] [Fintype ο]

/-- The plant's input in the loop of `feedback`: `u = N (D₂ C₁ x₁ + C₂ x₂ + v)`, where `x₁`,
`x₂` are the states of the plant and the controller and `v` the outside input. It solves the
loop equation when `N` is the inverse of `1 - D₂ D₁` (`feedback_loop`). -/
def feedbackInput (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ο ι) (N : Matrix ι ι R)
    (x₁ : σ₁ → R) (x₂ : σ₂ → R) (v : ι → R) : ι → R :=
  N *ᵥ (G₂.D *ᵥ (G₁.C *ᵥ x₁) + G₂.C *ᵥ x₂ + v)

/-- A plant `G₁` and a controller `G₂` in a feedback loop: the controller reads the plant's
output `y₁`, and the plant's input is the controller's output plus the outside input,
`u = y₂ + v`. Both may have a direct term (`D₁`, `D₂`); `N` must be the inverse of
`1 - D₂ D₁` (hypothesis `(1 - D₂ D₁) N = 1` in the theorems). The state is the plant's and
the controller's together (`σ₁ ⊕ σ₂`); the output is the plant's. With `u = N w`,
`w = D₂ C₁ x₁ + C₂ x₂ + v`, the matrices below are those of `x₁ ↦ A₁ x₁ + B₁ u`,
`x₂ ↦ A₂ x₂ + B₂ (C₁ x₁ + D₁ u)` and `y₁ = C₁ x₁ + D₁ u`. -/
def feedback (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ο ι) (N : Matrix ι ι R) :
    StateSpace R (σ₁ ⊕ σ₂) ι ο where
  A := fromBlocks (G₁.A + G₁.B * N * G₂.D * G₁.C) (G₁.B * N * G₂.C)
    (G₂.B * G₁.C + G₂.B * G₁.D * N * G₂.D * G₁.C) (G₂.A + G₂.B * G₁.D * N * G₂.C)
  B := fromRows (G₁.B * N) (G₂.B * G₁.D * N)
  C := fromCols (G₁.C + G₁.D * N * G₂.D * G₁.C) (G₁.D * N * G₂.C)
  D := G₁.D * N

/-- The combined system steps the plant with the loop input `u`, and the controller with the
plant's output under `u`. This holds for any `N`; that `u` solves the loop equation needs
`(1 - D₂ D₁) N = 1` (`feedback_loop`). -/
theorem feedback_step (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ο ι)
    (N : Matrix ι ι R) (x₁ : σ₁ → R) (x₂ : σ₂ → R) (v : ι → R) :
    (feedback G₁ G₂ N).step (Sum.elim x₁ x₂) v =
      Sum.elim (G₁.step x₁ (feedbackInput G₁ G₂ N x₁ x₂ v))
        (G₂.step x₂ (G₁.output x₁ (feedbackInput G₁ G₂ N x₁ x₂ v))) := by
  funext i
  cases i <;>
  · simp only [feedback, feedbackInput, step, output, fromBlocks_mulVec, fromRows_mulVec,
      Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
      add_mulVec, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
    abel

/-- The combined system's output is the plant's output under the loop input. -/
theorem feedback_output (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ο ι)
    (N : Matrix ι ι R) (x₁ : σ₁ → R) (x₂ : σ₂ → R) (v : ι → R) :
    (feedback G₁ G₂ N).output (Sum.elim x₁ x₂) v =
      G₁.output x₁ (feedbackInput G₁ G₂ N x₁ x₂ v) := by
  simp only [feedback, feedbackInput, output, fromCols_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, add_mulVec, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  abel

variable [DecidableEq ι]

/-- The loop input solves the loop equation: it equals the controller's output (the
controller reading the plant's output under that same input) plus the outside input. Needs
`(1 - D₂ D₁) N = 1`. -/
theorem feedback_loop (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ο ι)
    (N : Matrix ι ι R) (hN : (1 - G₂.D * G₁.D) * N = 1) (x₁ : σ₁ → R) (x₂ : σ₂ → R)
    (v : ι → R) :
    feedbackInput G₁ G₂ N x₁ x₂ v =
      G₂.output x₂ (G₁.output x₁ (feedbackInput G₁ G₂ N x₁ x₂ v)) + v := by
  -- `(1 - D₂ D₁) N = 1` says `N w = w + D₂ D₁ N w` for every vector `w`
  have hw : ∀ w, N *ᵥ w = w + G₂.D *ᵥ (G₁.D *ᵥ (N *ᵥ w)) := fun w => by
    have h := congrArg (· *ᵥ w) hN
    simp only [Matrix.sub_mul, one_mul, sub_mulVec, one_mulVec, ← mulVec_mulVec] at h
    exact eq_add_of_sub_eq h
  unfold feedbackInput
  conv_lhs => rw [hw]
  simp only [output, mulVec_add]
  abel

/-- The loop equation has no other solution: any input `u` with `u = y₂ + v`, where `y₂` is
the controller's output when it reads the plant's output under `u`, is the loop input. Needs
`(1 - D₂ D₁) N = 1`. -/
theorem feedback_unique (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ο ι)
    (N : Matrix ι ι R) (hN : (1 - G₂.D * G₁.D) * N = 1) (x₁ : σ₁ → R) (x₂ : σ₂ → R)
    (v u : ι → R) (hu : u = G₂.output x₂ (G₁.output x₁ u) + v) :
    u = feedbackInput G₁ G₂ N x₁ x₂ v := by
  have hN' : N * (1 - G₂.D * G₁.D) = 1 := mul_eq_one_comm.mp hN
  have h : (1 - G₂.D * G₁.D) *ᵥ u = G₂.D *ᵥ (G₁.C *ᵥ x₁) + G₂.C *ᵥ x₂ + v := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec]
    nth_rewrite 1 [hu]
    simp only [output, mulVec_add]
    abel
  calc u = (N * (1 - G₂.D * G₁.D)) *ᵥ u := by rw [hN', one_mulVec]
    _ = feedbackInput G₁ G₂ N x₁ x₂ v := by rw [← mulVec_mulVec, h, feedbackInput]

end Loop

end StateSpace

end Englib
