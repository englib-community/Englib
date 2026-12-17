/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.Matrix.Block
public import Englib.Core.Dynamics.StateSpace
public import Englib.Core.QuadForm
public import Englib.Core.QuadForm.Convex
public import Englib.Core.MatQ
public import Englib.Control.InvariantEllipsoid.Defs

/-!
# Invariant ellipsoids: a safe operating region with limits on inputs and states

A controller `u = K x` is designed for a linear model, but real actuators saturate: a motor
gives at most its torque, a valve opens at most fully. Inside a region where the commands
stay within their limits, the linear model holds and its guarantees apply. This module
certifies such a region: an **ellipsoid** `V(x) = xᵀ P x ≤ 1` that

* is **invariant**: a motion that starts in it stays in it, for every disturbance with
  `|w|² ≤ μ` at each step;
* respects **limits**: for given rows `h_j` and bounds `b_j²`, `(h_j · x)² ≤ b_j²` everywhere
  in the ellipsoid. With the rows of `K`, the commands never exceed the actuator limits; with
  rows that pick states, the states stay within their limits.

The closed loop is a state-space system `x[k+1] = A x[k] + B w[k]` (here `A` is the closed-loop
matrix, `B` the disturbance input). An **invariant-ellipsoid certificate** gives `P`, a decay
factor `λ`, a disturbance weight `κ` and a disturbance bound `μ` with

* `M = [[λ P − AᵀPA, −AᵀPB], [−BᵀPA, κ I − BᵀPB]] ≽ 0`, so that
  `V(x[k+1]) ≤ λ V(x[k]) + κ |w[k]|²`;
* `0 ≤ λ`, `0 ≤ κ` and `λ + κ μ ≤ 1`, so that `V ≤ 1` is kept;
* for each limit `j`, `N_j = [[b_j², h_jᵀ], [h_j, P]] ≽ 0` and `b_j² > 0`, so that
  `(h_j · x)² ≤ b_j² V(x)`.

## Main definitions

* `StateSpace.invMatrix G P λ κ`: the matrix `M` above.
* `StateSpace.limitMatrix P h b²`: the matrix `N` above.
* `StateSpace.InvariantEllipsoidCert`, `StateSpace.InvariantEllipsoidCert.Valid` (decidable
  over `ℚ`).

## Main statements

* `InvariantEllipsoidCertQ.valid_iff`: the checker's certificate (over `Rat`, without
  Mathlib) is valid exactly when the model's is.
* `StateSpace.quadForm_invMatrix`: `(x, w)ᵀ M (x, w) = λ V(x) + κ |w|² − V(x⁺)`.
* `StateSpace.sq_le_of_limitMatrix`: `N ≽ 0` and `b² > 0` give `(h · x)² ≤ b² V(x)`.
* `StateSpace.InvariantEllipsoidCert.Valid.step_le`: `V(x⁺) ≤ λ V(x) + κ |w|²`.
* `StateSpace.InvariantEllipsoidCert.Valid.traj_le`: from `V(x₀) ≤ 1`, with `|w[k]|² ≤ μ` at
  every step, `V(x[k]) ≤ 1` for every `k`.
* `StateSpace.InvariantEllipsoidCert.Valid.limit_le`: then `(h_j · x[k])² ≤ b_j²` for every
  limit `j` and every `k`.
* `StateSpace.InvariantEllipsoidCert.Valid.decay`: without disturbance,
  `V(x[k]) ≤ λᵏ V(x₀)`.

## Implementation notes

The limits are proved for the closed-loop model inside the ellipsoid: they show that the
linear model is never left (no saturation), not that a saturated system behaves well. The
ellipsoid level is `1`; scale `P` for another level. Outside the ellipsoid nothing is
claimed. The continuous-time version is `Englib.Control.InvariantEllipsoid.Continuous`.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

invariant ellipsoid, actuator saturation, input bounds, state constraints, S-procedure,
bounded disturbance, reachable set

## Summary

- Contents: a safe operating region: an ellipsoid of starting states, kept under bounded
  disturbances, with limits on commands (actuator saturation) and states
- Results: `V(x⁺) ≤ λV(x) + κ|w|²`; from `V(x₀) ≤ 1`, **every limit `(h · x[k])² ≤ b²` at every
  step**

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset

namespace Englib

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- The invariance matrix of `G` for `P`, `λ` and `κ` (see the module docstring). -/
def invMatrix (G : StateSpace K σ ι ι) (P : Matrix σ σ K) (lam kappa : K) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) K :=
  fromBlocks (lam • P - G.Aᵀ * P * G.A) (-(G.Aᵀ * P * G.B)) (-(G.Bᵀ * P * G.A))
    (kappa • 1 - G.Bᵀ * P * G.B)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
/-- The quadratic form of the invariance matrix is the one-step balance:
`(x, w)ᵀ M (x, w) = λ V(x) + κ |w|² − V(A x + B w)`. -/
theorem quadForm_invMatrix (G : StateSpace K σ ι ι) (P : Matrix σ σ K) (lam kappa : K)
    (x : σ → K) (w : ι → K) :
    quadForm (invMatrix G P lam kappa) (Sum.elim x w) =
      lam * quadForm P x + kappa * (w ⬝ᵥ w) - quadForm P (G.step x w) := by
  simp only [quadForm, invMatrix, step, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, add_dotProduct,
    mulVec_add, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose]
  ring

end StateSpace

section Limit

variable {K : Type} [Field K] {σ : Type} [Fintype σ]

namespace StateSpace

/-- The limit matrix of a row `h` with bound `b²` (see the module docstring). -/
def limitMatrix (P : Matrix σ σ K) (h : σ → K) (b2 : K) : Matrix (Unit ⊕ σ) (Unit ⊕ σ) K :=
  fromBlocks (Matrix.of fun _ _ => b2) (Matrix.of fun _ j => h j) (Matrix.of fun i _ => h i) P

/-- The quadratic form of the limit matrix: `(t, x)ᵀ N (t, x) = b² t² + 2 t (h · x) + V(x)`. -/
theorem quadForm_limitMatrix (P : Matrix σ σ K) (h : σ → K) (b2 t : K) (x : σ → K) :
    quadForm (limitMatrix P h b2) (Sum.elim (fun _ => t) x) =
      b2 * t * t + 2 * t * (h ⬝ᵥ x) + quadForm P x := by
  have hA : (fun _ : Unit => t) ⬝ᵥ ((Matrix.of fun _ _ => b2) *ᵥ fun _ : Unit => t) =
      b2 * t * t := by
    simp [dotProduct, mulVec]
    ring
  have hB : (fun _ : Unit => t) ⬝ᵥ ((Matrix.of fun (_ : Unit) j => h j) *ᵥ x) =
      t * (h ⬝ᵥ x) := by
    simp [dotProduct, mulVec]
  have hC : x ⬝ᵥ ((Matrix.of fun i (_ : Unit) => h i) *ᵥ fun _ : Unit => t) =
      t * (h ⬝ᵥ x) := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Fintype.univ_unit, sum_singleton, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [quadForm, limitMatrix, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, hA, hB, hC]
  ring

/-- A limit matrix `≽ 0` with `b² > 0` bounds the row on the ellipsoid:
`(h · x)² ≤ b² V(x)`. -/
theorem sq_le_of_limitMatrix [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ]
    {P : Matrix σ σ K} {h : σ → K} {b2 : K} {L : Matrix (Unit ⊕ σ) (Unit ⊕ σ) K}
    {D : Unit ⊕ σ → K}
    (hN : PSDCert (limitMatrix P h b2) L D) (hb : 0 < b2) (x : σ → K) :
    (h ⬝ᵥ x) ^ 2 ≤ b2 * quadForm P x := by
  have := hN.nonneg (Sum.elim (fun _ => -(h ⬝ᵥ x) / b2) x)
  rw [quadForm_limitMatrix] at this
  have key : b2 * (-(h ⬝ᵥ x) / b2) * (-(h ⬝ᵥ x) / b2) + 2 * (-(h ⬝ᵥ x) / b2) * (h ⬝ᵥ x) =
      -((h ⬝ᵥ x) ^ 2 / b2) := by
    field_simp
    ring
  rw [key] at this
  have h2 : (h ⬝ᵥ x) ^ 2 / b2 ≤ quadForm P x := by linarith
  rwa [div_le_iff₀ hb, mul_comm] at h2

/-- **A limit matrix makes `P` positive semidefinite**: its lower-right block is `P`. -/
theorem quadForm_nonneg_of_limitMatrix [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ]
    {P : Matrix σ σ K} {h : σ → K} {b2 : K} {L : Matrix (Unit ⊕ σ) (Unit ⊕ σ) K}
    {D : Unit ⊕ σ → K} (hN : PSDCert (limitMatrix P h b2) L D) (x : σ → K) :
    0 ≤ quadForm P x := by
  have := hN.nonneg (Sum.elim (fun _ => 0) x)
  rw [quadForm_limitMatrix] at this
  simpa using this

end StateSpace

end Limit

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- An invariant-ellipsoid certificate: the invariance matrix and one limit matrix per
limit `j : β`, each with an `LDLᵀ` factorisation. -/
structure InvariantEllipsoidCert (σ ι β K : Type) where
  /-- The ellipsoid matrix: the region is `xᵀ P x ≤ 1`. -/
  P : Matrix σ σ K
  /-- The decay factor `λ` per step. -/
  lam : K
  /-- The weight `κ` of the disturbance. -/
  kappa : K
  /-- The bound `μ` on `|w|²` at each step. -/
  mu : K
  /-- Factor of the invariance matrix. -/
  L : Matrix (σ ⊕ ι) (σ ⊕ ι) K
  /-- Diagonal for the invariance matrix. -/
  D : σ ⊕ ι → K
  /-- The rows `h_j` of the limits. -/
  H : β → σ → K
  /-- The bounds `b_j²`. -/
  b2 : β → K
  /-- Factors of the limit matrices. -/
  Lb : β → Matrix (Unit ⊕ σ) (Unit ⊕ σ) K
  /-- Diagonals for the limit matrices. -/
  Db : β → Unit ⊕ σ → K

namespace InvariantEllipsoidCert

variable {β : Type} [Fintype β]

/-- Validity of an invariant-ellipsoid certificate for the closed loop `G`. -/
def Valid (G : StateSpace K σ ι ι) (c : InvariantEllipsoidCert σ ι β K) : Prop :=
  PSDCert (invMatrix G c.P c.lam c.kappa) c.L c.D ∧ 0 ≤ c.lam ∧ 0 ≤ c.kappa ∧
    c.lam + c.kappa * c.mu ≤ 1 ∧
    ∀ j, 0 < c.b2 j ∧ PSDCert (limitMatrix c.P (c.H j) (c.b2 j)) (c.Lb j) (c.Db j)

instance (G : StateSpace K σ ι ι) (c : InvariantEllipsoidCert σ ι β K) :
    Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

variable {G : StateSpace K σ ι ι} {c : InvariantEllipsoidCert σ ι β K}

omit [Fintype β] in
/-- **One step**: `V(x⁺) ≤ λ V(x) + κ |w|²`. -/
theorem Valid.step_le (h : c.Valid G) (x : σ → K) (w : ι → K) :
    quadForm c.P (G.step x w) ≤ c.lam * quadForm c.P x + c.kappa * (w ⬝ᵥ w) := by
  have := h.1.nonneg (Sum.elim x w)
  rw [quadForm_invMatrix] at this
  linarith

omit [Fintype β] in
/-- **Invariance in one step**: from `V(x) ≤ 1` and `|w|² ≤ μ`, `V(x⁺) ≤ 1`. -/
theorem Valid.step_inv (h : c.Valid G) {x : σ → K} {w : ι → K} (hx : quadForm c.P x ≤ 1)
    (hw : w ⬝ᵥ w ≤ c.mu) : quadForm c.P (G.step x w) ≤ 1 := by
  have := h.step_le x w
  obtain ⟨-, hl, hk, hsum, -⟩ := h
  nlinarith [mul_le_mul_of_nonneg_left hx hl, mul_le_mul_of_nonneg_left hw hk]

omit [Fintype β] in
/-- **The ellipsoid is invariant**: a motion that starts with `V(x₀) ≤ 1`, under disturbances
with `|w[k]|² ≤ μ` at every step, keeps `V(x[k]) ≤ 1` for every `k`. -/
theorem Valid.traj_le (h : c.Valid G) {x₀ : σ → K} (h0 : quadForm c.P x₀ ≤ 1)
    {w : ℕ → ι → K} (hw : ∀ k, w k ⬝ᵥ w k ≤ c.mu) (k : ℕ) :
    quadForm c.P (G.traj x₀ w k) ≤ 1 := by
  induction k with
  | zero => simpa [traj] using h0
  | succ k ih => simpa [traj] using h.step_inv ih (hw k)

omit [Fintype β] in
/-- **The limits hold forever**: under the same conditions, `(h_j · x[k])² ≤ b_j²` for every
limit `j` and every step `k`. With the rows of the gain `K`, the commands never exceed the
actuator limits. -/
theorem Valid.limit_le (h : c.Valid G) {x₀ : σ → K} (h0 : quadForm c.P x₀ ≤ 1)
    {w : ℕ → ι → K} (hw : ∀ k, w k ⬝ᵥ w k ≤ c.mu) (j : β) (k : ℕ) :
    (c.H j ⬝ᵥ G.traj x₀ w k) ^ 2 ≤ c.b2 j := by
  obtain ⟨hb, hN⟩ := h.2.2.2.2 j
  have h1 := sq_le_of_limitMatrix hN hb (G.traj x₀ w k)
  have h2 := h.traj_le h0 hw k
  nlinarith [mul_le_mul_of_nonneg_left h2 hb.le]

omit [Fintype β] in
/-- **The limits hold from every start in the hull of a few**: if every point of `S` is in the
ellipsoid (`sᵀPs ≤ 1`), then from every `x₀` in the convex hull of `S`, for every disturbance
with `|w[k]|² ≤ μ`, `(h_j · x[k])² ≤ b_j²` at every step. For instance, the corners of a box
of starting states cover the whole box. -/
theorem Valid.limit_le_of_mem_convexHull (h : c.Valid G) {S : Set (σ → K)}
    (hS : ∀ s ∈ S, quadForm c.P s ≤ 1) {x₀ : σ → K} (hx : x₀ ∈ convexHull K S)
    {w : ℕ → ι → K} (hw : ∀ k, w k ⬝ᵥ w k ≤ c.mu) (j : β) (k : ℕ) :
    (c.H j ⬝ᵥ G.traj x₀ w k) ^ 2 ≤ c.b2 j :=
  h.limit_le (quadForm_le_of_mem_convexHull
    (quadForm_nonneg_of_limitMatrix (h.2.2.2.2 j).2) hS hx) hw j k

omit [Fintype β] in
/-- **Decay without disturbance**: `V(x[k]) ≤ λᵏ V(x₀)`. -/
theorem Valid.decay (h : c.Valid G) (x₀ : σ → K) (k : ℕ) :
    quadForm c.P (G.traj x₀ (fun _ => 0) k) ≤ c.lam ^ k * quadForm c.P x₀ := by
  induction k with
  | zero => simp [traj]
  | succ k ih =>
    have := h.step_le (G.traj x₀ (fun _ => 0) k) (0 : ι → K)
    simp only [dotProduct_zero, mul_zero, add_zero] at this
    calc quadForm c.P (G.traj x₀ (fun _ => 0) (k + 1))
        ≤ c.lam * quadForm c.P (G.traj x₀ (fun _ => 0) k) := by simpa [traj] using this
      _ ≤ c.lam * (c.lam ^ k * quadForm c.P x₀) := mul_le_mul_of_nonneg_left ih h.2.1
      _ = c.lam ^ (k + 1) * quadForm c.P x₀ := by ring

end InvariantEllipsoidCert

end StateSpace

/-! ### The checker's definitions are the model's -/

namespace InvariantEllipsoidCertQ

variable {n m k : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : InvariantEllipsoidCertQ n m k) :
    StateSpace.InvariantEllipsoidCert (Fin n) (Fin m) (Fin k) ℚ :=
  ⟨c.P, c.lam, c.kappa, c.mu, c.L, c.D, c.H, c.b2, c.Lb, c.Db⟩

/-- **The checker's invariance matrix is `StateSpace.invMatrix`.** -/
theorem invMatrix_eq (G : DLTIQ n m m) (P : Fin n → Fin n → ℚ) (lam kappa : ℚ) :
    invMatrix G P lam kappa = MatQ.ofMat (StateSpace.invMatrix G.toDLTI P lam kappa) := by
  simp only [invMatrix, MatQ.memo_eq, MatQ.mul_eq, MatQ.transpose_eq, MatQ.sub_eq,
    MatQ.neg_eq, MatQ.smul_eq, MatQ.one_eq, MatQ.fromBlocks_eq]
  rfl

/-- **The checker's limit matrix is `StateSpace.limitMatrix`.** -/
theorem limitMatrix_eq (P : Fin n → Fin n → ℚ) (h : Fin n → ℚ) (b2 : ℚ) :
    limitMatrix P h b2 = MatQ.ofMat (StateSpace.limitMatrix P h b2) := by
  simp only [limitMatrix, MatQ.fromBlocks_eq]
  rfl

/-- **The checker's validity is the model's.** -/
theorem valid_iff {G : DLTIQ n m m} {c : InvariantEllipsoidCertQ n m k} :
    c.Valid G ↔ c.toCert.Valid G.toDLTI := by
  simp only [Valid, StateSpace.InvariantEllipsoidCert.Valid, toCert, invMatrix_eq,
    limitMatrix_eq, MatQ.psdCert_iff]

end InvariantEllipsoidCertQ

end Englib
