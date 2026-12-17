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
public import Englib.Control.LQR.Defs

/-!
# Optimal control: how close a state feedback is to the best (linear-quadratic)

For `x[k+1] = A x[k] + B u[k]`, a controller is judged by the cost
`J = Σ_k (x[k]ᵀ Q x[k] + u[k]ᵀ R u[k])`: `Q` weighs how far the states are from rest, `R` how
much command is spent. The best controller for this cost (the linear-quadratic regulator) is a
state feedback `u = F x` whose gain comes from the Riccati equation; its exact solution is
seldom rational, so a program computes it in floating point.

This file does not trust that computation. A certificate gives two matrices and proves

* an **upper bound** for the given gain `F`: its cost from `x₀` is at most `x₀ᵀ P x₀`;
* a **lower bound** for **every** input sequence, whatever controller produced it:
  its cost up to step `N`, plus `x[N]ᵀ Pₗ x[N]`, is at least `x₀ᵀ Pₗ x₀`;
* and, with `(1 + δ) Pₗ − P ≽ 0`, that the gain is **within the factor `1 + δ` of the best**:
  its cost is at most `1 + δ` times that of any input sequence that brings the state to rest.

The conditions are three linear matrix inequalities, each proved by an `LDLᵀ` factorisation:

* `P − (A + BF)ᵀ P (A + BF) − Q − Fᵀ R F ≽ 0` (the cost of `F` is at most `xᵀPx`),
* `[[Q + AᵀPₗA − Pₗ, AᵀPₗB], [BᵀPₗA, R + BᵀPₗB]] ≽ 0` (no input does better than `xᵀPₗx`),
* `(1 + δ) Pₗ − P ≽ 0`,

and `P ≽ 0`, `δ ≥ 0`.

## Main definitions

* `StateSpace.stageCost Q R x u`: `xᵀ Q x + uᵀ R u`.
* `StateSpace.cost G Q R x₀ u N`: the cost of the first `N` steps.
* `StateSpace.fbTraj G F x₀`, `StateSpace.fbInput G F x₀`: the motion under `u = F x`.
* `StateSpace.lqrUpperMatrix`, `StateSpace.lqrLowerMatrix`.
* `StateSpace.LQRCert`, `StateSpace.LQRCert.Valid` (decidable over `ℚ`).

## Main statements

* `LQRCertQ.valid_iff`: the checker's certificate (over `Rat`, without Mathlib) is valid
  exactly when the model's is.
* `StateSpace.LQRCert.Valid.cost_le`: the cost of `F` over any horizon is at most `x₀ᵀ P x₀`.
* `StateSpace.LQRCert.Valid.le_cost`: every input sequence `u` has
  `x₀ᵀ Pₗ x₀ ≤ J_N(u) + x[N]ᵀ Pₗ x[N]`.
* `StateSpace.LQRCert.Valid.cost_le_gap`: `J(F) ≤ (1 + δ) (J_N(u) + x[N]ᵀ Pₗ x[N])` for every
  input sequence `u` and horizons.
* `StateSpace.LQRCert.Valid.cost_le_gap_of_rest`: `J(F) ≤ (1 + δ) J_N(u)` for every `u` that
  brings the state to rest at step `N`.

## Implementation notes

`Q` and `R` need not be positive semidefinite for the theorems. The lower bound compares with
every input sequence, not only with state feedbacks; it says nothing about a model other than
`A`, `B` (an uncertain plant needs a robust certificate). The cost is the deterministic sum
above, without noise (`Englib.Control.HTwo` treats white noise as impulses).

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi], section 10.3 (bounds on the optimal quadratic cost)

## Tags

LQR, linear-quadratic regulator, optimal control, Riccati inequality, optimality gap, certificate

## Summary

- Contents: optimal state feedback (linear-quadratic regulator): the cost `Σ xᵀQx + uᵀRu` of a gain
  `u = F x`, bounds from three matrix inequalities
- Results: the gain costs **at most `x₀ᵀPx₀`**; **no input sequence costs less than `x₀ᵀPl x₀`**
  (with its end state); so **within `1 + gap` of the best**

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset

namespace Englib

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι ο : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- The cost of one step: `xᵀ Q x + uᵀ R u`. -/
def stageCost (Q : Matrix σ σ K) (R : Matrix ι ι K) (x : σ → K) (u : ι → K) : K :=
  quadForm Q x + quadForm R u

/-- The cost of the first `N` steps from `x₀` under the input sequence `u`. -/
def cost (G : StateSpace K σ ι ο) (Q : Matrix σ σ K) (R : Matrix ι ι K) (x₀ : σ → K)
    (u : ℕ → ι → K) (N : ℕ) : K :=
  ∑ k ∈ range N, stageCost Q R (G.traj x₀ u k) (u k)

/-- The motion from `x₀` under the state feedback `u = F x`. -/
def fbTraj (G : StateSpace K σ ι ο) (F : Matrix ι σ K) (x₀ : σ → K) : ℕ → σ → K
  | 0 => x₀
  | k + 1 => G.step (fbTraj G F x₀ k) (F *ᵥ fbTraj G F x₀ k)

/-- The commands the state feedback `u = F x` gives along its motion from `x₀`. -/
def fbInput (G : StateSpace K σ ι ο) (F : Matrix ι σ K) (x₀ : σ → K) (k : ℕ) : ι → K :=
  F *ᵥ fbTraj G F x₀ k

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] [DecidableEq ι] in
/-- The motion under the feedback is the trajectory of the model under its own commands. -/
theorem traj_fbInput (G : StateSpace K σ ι ο) (F : Matrix ι σ K) (x₀ : σ → K) (k : ℕ) :
    G.traj x₀ (fbInput G F x₀) k = fbTraj G F x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [traj_succ, ih]; rfl

/-- The upper-bound matrix `P − (A + BF)ᵀ P (A + BF) − Q − Fᵀ R F`. -/
def lqrUpperMatrix (G : StateSpace K σ ι ο) (Q : Matrix σ σ K) (R : Matrix ι ι K)
    (F : Matrix ι σ K) (P : Matrix σ σ K) : Matrix σ σ K :=
  P - (G.A + G.B * F)ᵀ * P * (G.A + G.B * F) - Q - Fᵀ * R * F

/-- The lower-bound matrix `[[Q + AᵀPA − P, AᵀPB], [BᵀPA, R + BᵀPB]]`, on states then inputs. -/
def lqrLowerMatrix (G : StateSpace K σ ι ο) (Q : Matrix σ σ K) (R : Matrix ι ι K)
    (P : Matrix σ σ K) : Matrix (σ ⊕ ι) (σ ⊕ ι) K :=
  fromBlocks (Q + G.Aᵀ * P * G.A - P) (G.Aᵀ * P * G.B) (G.Bᵀ * P * G.A) (R + G.Bᵀ * P * G.B)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] [DecidableEq ι] in
/-- `(a + b)ᵀ P (a + b)` expanded, without assuming `P` symmetric. -/
theorem quadForm_add (P : Matrix σ σ K) (a b : σ → K) :
    quadForm P (a + b) = quadForm P a + a ⬝ᵥ (P *ᵥ b) + b ⬝ᵥ (P *ᵥ a) + quadForm P b := by
  simp only [quadForm, mulVec_add, dotProduct_add, add_dotProduct]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] [DecidableEq ι] in
/-- `xᵀ (P − (A + BF)ᵀP(A + BF) − Q − FᵀRF) x` is `V(x) − V(x⁺) − ℓ(x, F x)`, with
`x⁺ = A x + B F x` and `V(x) = xᵀ P x`. -/
theorem quadForm_lqrUpperMatrix (G : StateSpace K σ ι ο) (Q : Matrix σ σ K) (R : Matrix ι ι K)
    (F : Matrix ι σ K) (P : Matrix σ σ K) (x : σ → K) :
    quadForm (lqrUpperMatrix G Q R F P) x = quadForm P x -
      quadForm P (G.step x (F *ᵥ x)) - stageCost Q R x (F *ᵥ x) := by
  have hstep : G.step x (F *ᵥ x) = (G.A + G.B * F) *ᵥ x := by
    rw [step, add_mulVec, mulVec_mulVec]
  rw [hstep, stageCost]
  simp only [quadForm, lqrUpperMatrix, sub_mulVec, dotProduct_sub, ← mulVec_mulVec]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] [DecidableEq ι] in
/-- The lower-bound matrix on `(x, u)` is `ℓ(x, u) + V(A x + B u) − V(x)`. -/
theorem quadForm_lqrLowerMatrix (G : StateSpace K σ ι ο) (Q : Matrix σ σ K) (R : Matrix ι ι K)
    (P : Matrix σ σ K) (x : σ → K) (u : ι → K) :
    quadForm (lqrLowerMatrix G Q R P) (Sum.elim x u) =
      stageCost Q R x u + quadForm P (G.step x u) - quadForm P x := by
  rw [step, quadForm_add, stageCost]
  simp only [quadForm, lqrLowerMatrix, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, sub_mulVec, dotProduct_add,
    dotProduct_sub, ← mulVec_mulVec]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose]
  ring

/-- A certificate that the gain `F` is within `1 + gap` of the best for the cost `Q`, `R`:
the upper-bound matrix `P`, the lower-bound matrix `Pl`, and `LDLᵀ` factorisations. -/
structure LQRCert (σ ι K : Type) where
  /-- The gain: the command is `u = F x`. -/
  F : Matrix ι σ K
  /-- Upper bound: the cost of `F` from `x` is at most `xᵀ P x`. -/
  P : Matrix σ σ K
  /-- Lower bound: no input sequence costs less than `xᵀ Pl x` (with its end state). -/
  Pl : Matrix σ σ K
  /-- The claimed gap `δ`: the cost of `F` is at most `1 + δ` times the best. -/
  gap : K
  /-- Factor of `P`. -/
  L₀ : Matrix σ σ K
  /-- Diagonal for `P`. -/
  D₀ : σ → K
  /-- Factor of the upper-bound matrix. -/
  LU : Matrix σ σ K
  /-- Diagonal for the upper-bound matrix. -/
  DU : σ → K
  /-- Factor of the lower-bound matrix (states, then inputs). -/
  LL : Matrix (σ ⊕ ι) (σ ⊕ ι) K
  /-- Diagonal for the lower-bound matrix. -/
  DL : σ ⊕ ι → K
  /-- Factor of `(1 + gap) Pl − P`. -/
  LG : Matrix σ σ K
  /-- Diagonal for `(1 + gap) Pl − P`. -/
  DG : σ → K

namespace LQRCert

/-- Validity of an optimal-control certificate for the model `G` and the weights `Q`, `R`. -/
def Valid (G : StateSpace K σ ι ο) (Q : Matrix σ σ K) (R : Matrix ι ι K) (c : LQRCert σ ι K) :
    Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (lqrUpperMatrix G Q R c.F c.P) c.LU c.DU ∧
    PSDCert (lqrLowerMatrix G Q R c.Pl) c.LL c.DL ∧
    PSDCert ((1 + c.gap) • c.Pl - c.P) c.LG c.DG ∧ 0 ≤ c.gap

instance (G : StateSpace K σ ι ο) (Q : Matrix σ σ K) (R : Matrix ι ι K) (c : LQRCert σ ι K) :
    Decidable (c.Valid G Q R) :=
  by unfold Valid; infer_instance

variable {G : StateSpace K σ ι ο} {Q : Matrix σ σ K} {R : Matrix ι ι K} {c : LQRCert σ ι K}

/-- The cost of `F` over `N` steps plus `V(x[N])` is at most `V(x₀)`, with `V(x) = xᵀ P x`. -/
theorem Valid.cost_add_le (h : c.Valid G Q R) (x₀ : σ → K) (N : ℕ) :
    cost G Q R x₀ (fbInput G c.F x₀) N + quadForm c.P (fbTraj G c.F x₀ N) ≤
      quadForm c.P x₀ := by
  induction N with
  | zero => simp [cost, fbTraj]
  | succ N ih =>
    have hU := h.2.1.nonneg (fbTraj G c.F x₀ N)
    rw [quadForm_lqrUpperMatrix] at hU
    rw [cost, sum_range_succ, ← cost, traj_fbInput]
    have : fbTraj G c.F x₀ (N + 1) = G.step (fbTraj G c.F x₀ N) (c.F *ᵥ fbTraj G c.F x₀ N) :=
      rfl
    rw [this]
    simp only [fbInput] at ih ⊢
    linarith

/-- **Cost of the gain**: from `x₀`, the state feedback `u = F x` costs at most `x₀ᵀ P x₀`
over every horizon. -/
theorem Valid.cost_le (h : c.Valid G Q R) (x₀ : σ → K) (N : ℕ) :
    cost G Q R x₀ (fbInput G c.F x₀) N ≤ quadForm c.P x₀ := by
  linarith [h.cost_add_le x₀ N, h.1.nonneg (fbTraj G c.F x₀ N)]

/-- **No controller does better than `Pl`**: for every input sequence `u` and horizon `N`,
`x₀ᵀ Pl x₀ ≤ J_N(u) + x[N]ᵀ Pl x[N]`. -/
theorem Valid.le_cost (h : c.Valid G Q R) (x₀ : σ → K) (u : ℕ → ι → K) (N : ℕ) :
    quadForm c.Pl x₀ ≤ cost G Q R x₀ u N + quadForm c.Pl (G.traj x₀ u N) := by
  induction N with
  | zero => simp [cost]
  | succ N ih =>
    have hL := h.2.2.1.nonneg (Sum.elim (G.traj x₀ u N) (u N))
    rw [quadForm_lqrLowerMatrix] at hL
    rw [cost, sum_range_succ, ← cost, traj_succ]
    linarith

/-- `xᵀ P x ≤ (1 + δ) xᵀ Pl x`. -/
theorem Valid.quadForm_le_gap (h : c.Valid G Q R) (x : σ → K) :
    quadForm c.P x ≤ (1 + c.gap) * quadForm c.Pl x := by
  have := h.2.2.2.1.nonneg x
  rw [quadForm_sub, quadForm_smul] at this
  linarith

/-- **Within `1 + δ` of the best**: the cost of `F` over any horizon `N` is at most `1 + δ`
times `J_M(u) + x[M]ᵀ Pl x[M]`, for every input sequence `u` and horizon `M`. -/
theorem Valid.cost_le_gap (h : c.Valid G Q R) (x₀ : σ → K) (u : ℕ → ι → K) (N M : ℕ) :
    cost G Q R x₀ (fbInput G c.F x₀) N ≤
      (1 + c.gap) * (cost G Q R x₀ u M + quadForm c.Pl (G.traj x₀ u M)) := by
  have h1 := h.cost_le x₀ N
  have h2 := h.quadForm_le_gap x₀
  have h3 := mul_le_mul_of_nonneg_left (h.le_cost x₀ u M) (by linarith [h.2.2.2.2] :
    (0 : K) ≤ 1 + c.gap)
  linarith

/-- **Within `1 + δ` of every input that brings the state to rest**: if `u` brings the state
to rest at step `M`, the cost of `F` over any horizon is at most `(1 + δ) J_M(u)`. -/
theorem Valid.cost_le_gap_of_rest (h : c.Valid G Q R) (x₀ : σ → K) (u : ℕ → ι → K)
    {M : ℕ} (hM : G.traj x₀ u M = 0) (N : ℕ) :
    cost G Q R x₀ (fbInput G c.F x₀) N ≤ (1 + c.gap) * cost G Q R x₀ u M := by
  have := h.cost_le_gap x₀ u N M
  rwa [hM, quadForm, mulVec_zero, dotProduct_zero, add_zero] at this

end LQRCert

end StateSpace

/-! ### The checker's definitions are the model's -/

namespace LQRCertQ

variable {n m p : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : LQRCertQ n m) : StateSpace.LQRCert (Fin n) (Fin m) ℚ :=
  ⟨c.F, c.P, c.Pl, c.gap, c.L₀, c.D₀, c.LU, c.DU, c.LL, c.DL, c.LG, c.DG⟩

/-- **The checker's upper-bound matrix is `StateSpace.lqrUpperMatrix`.** -/
theorem upperMatrix_eq (G : DLTIQ n m p) (Q : Fin n → Fin n → ℚ) (R : Fin m → Fin m → ℚ)
    (F : Fin m → Fin n → ℚ) (P : Fin n → Fin n → ℚ) :
    upperMatrix G Q R F P = MatQ.ofMat (StateSpace.lqrUpperMatrix G.toDLTI Q R F P) := by
  simp only [upperMatrix, MatQ.memo_eq, MatQ.mul_eq, MatQ.transpose_eq, MatQ.add_eq,
    MatQ.sub_eq]
  rfl

/-- **The checker's lower-bound matrix is `StateSpace.lqrLowerMatrix`.** -/
theorem lowerMatrix_eq (G : DLTIQ n m p) (Q : Fin n → Fin n → ℚ) (R : Fin m → Fin m → ℚ)
    (P : Fin n → Fin n → ℚ) :
    lowerMatrix G Q R P = MatQ.ofMat (StateSpace.lqrLowerMatrix G.toDLTI Q R P) := by
  simp only [lowerMatrix, MatQ.memo_eq, MatQ.mul_eq, MatQ.transpose_eq, MatQ.add_eq,
    MatQ.sub_eq, MatQ.fromBlocks_eq]
  rfl

/-- **The checker's validity is the model's.** -/
theorem valid_iff {G : DLTIQ n m p} {Q : Fin n → Fin n → ℚ} {R : Fin m → Fin m → ℚ}
    {c : LQRCertQ n m} : c.Valid G Q R ↔ c.toCert.Valid G.toDLTI Q R := by
  simp only [Valid, StateSpace.LQRCert.Valid, toCert, upperMatrix_eq, lowerMatrix_eq,
    MatQ.sub_eq, MatQ.smul_eq, MatQ.psdCert_iff]

end LQRCertQ

end Englib
