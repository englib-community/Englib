/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Englib.Control.InvariantEllipsoid
public import Englib.Core.QuadForm.Deriv
public import Englib.Control.InvariantEllipsoid.Continuous.Defs

/-!
# Invariant ellipsoids in continuous time

The continuous-time companion of `Englib.Control.InvariantEllipsoid`. For the closed loop
`ẋ = A x + B w` (`A` the closed-loop matrix, `w` a disturbance with `|w(t)|² ≤ μ`), an
ellipsoid `V(x) = xᵀ P x ≤ 1` is **invariant** and keeps every limit `(h_j · x)² ≤ b_j²`
when

* `M = [[−(AᵀP + PA) − α P, −PB], [−BᵀP, κ I]] ≽ 0`, so that `V̇ ≤ −α V + κ |w|²`;
* `0 ≤ κ` and `κ μ ≤ α`, so that `V̇ ≤ 0` on the boundary `V = 1`;
* each limit matrix `N_j = [[b_j², h_jᵀ], [h_j, P]] ≽ 0` with `b_j² > 0`
  (`StateSpace.limitMatrix`).

## Main definitions

* `StateSpace.ctInvMatrix G P α κ`: the matrix `M` above.
* `StateSpace.CTInvariantEllipsoidCert`, `StateSpace.CTInvariantEllipsoidCert.Valid`
  (decidable over `ℚ`).

## Main statements

* `CTInvariantEllipsoidCertQ.valid_iff`: the checker's certificate (over `Rat`, without
  Mathlib) is valid exactly when the model's is.
* `StateSpace.quadForm_ctInvMatrix`: `(x, w)ᵀ M (x, w) = −V̇ − α V(x) + κ |w|²`.
* `StateSpace.CTInvariantEllipsoidCert.Valid.inv`: from `V(x(0)) ≤ 1`, with `|w(t)|² ≤ μ`,
  `V(x(t)) ≤ 1` for every `t ≥ 0`.
* `StateSpace.CTInvariantEllipsoidCert.Valid.limit_le`: then `(h_j · x(t))² ≤ b_j²`.
* `StateSpace.CTInvariantEllipsoidCert.Valid.decay`: without disturbance,
  `V(x(t)) ≤ e^{−αt} V(x(0))`.

## Implementation notes

Checked over `ℚ` and cast to `ℝ` (`Valid.map_rat`). The proofs use that
`t ↦ e^{αt} (V(x(t)) − 1)` does not increase. As in discrete time, the limits show that the
linear closed loop is never left inside the ellipsoid; nothing is claimed outside it.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

invariant ellipsoid, actuator saturation, input bounds, bounded disturbance, continuous time

## Summary

- Contents: the same in continuous time
- Results: `V̇ ≤ −αV + κ|w|²`; **`(h · x(t))² ≤ b²` for every `t ≥ 0`**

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

/-- The continuous-time invariance matrix of `G` for `P`, `α` and `κ` (see the module
docstring). -/
def ctInvMatrix (G : StateSpace K σ ι ι) (P : Matrix σ σ K) (alpha kappa : K) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) K :=
  fromBlocks (-(G.Aᵀ * P + P * G.A) - alpha • P) (-(P * G.B)) (-(G.Bᵀ * P)) (kappa • 1)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
/-- The quadratic form of the invariance matrix: `(x, w)ᵀ M (x, w) = −V̇ − α V(x) + κ |w|²`,
with `V̇ = (A x + B w)ᵀ P x + xᵀ P (A x + B w)`. -/
theorem quadForm_ctInvMatrix (G : StateSpace K σ ι ι) (P : Matrix σ σ K) (alpha kappa : K)
    (x : σ → K) (w : ι → K) :
    quadForm (ctInvMatrix G P alpha kappa) (Sum.elim x w) =
      -(G.step x w ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ G.step x w)) - alpha * quadForm P x +
        kappa * (w ⬝ᵥ w) := by
  simp only [quadForm, ctInvMatrix, step, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, add_dotProduct,
    mulVec_add, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose]
  ring

end Field

/-- A continuous-time invariant-ellipsoid certificate. -/
structure CTInvariantEllipsoidCert (σ ι β K : Type) where
  /-- The ellipsoid matrix: the region is `xᵀ P x ≤ 1`. -/
  P : Matrix σ σ K
  /-- The decay rate `α`. -/
  alpha : K
  /-- The weight `κ` of the disturbance. -/
  kappa : K
  /-- The bound `μ` on `|w(t)|²`. -/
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

namespace CTInvariantEllipsoidCert

variable {β : Type} [Fintype β]

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Validity of a continuous invariant-ellipsoid certificate for the closed loop `G`. -/
def Valid (G : StateSpace K σ ι ι) (c : CTInvariantEllipsoidCert σ ι β K) : Prop :=
  PSDCert (ctInvMatrix G c.P c.alpha c.kappa) c.L c.D ∧ 0 ≤ c.kappa ∧
    c.kappa * c.mu ≤ c.alpha ∧
    ∀ j, 0 < c.b2 j ∧ PSDCert (limitMatrix c.P (c.H j) (c.b2 j)) (c.Lb j) (c.Db j)

instance (G : StateSpace K σ ι ι) (c : CTInvariantEllipsoidCert σ ι β K) :
    Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

omit [Fintype β] in
/-- **Dissipation**: `V̇ ≤ −α V(x) + κ |w|²`. -/
theorem Valid.deriv_le {G : StateSpace K σ ι ι} {c : CTInvariantEllipsoidCert σ ι β K}
    (h : c.Valid G) (x : σ → K) (w : ι → K) :
    G.step x w ⬝ᵥ (c.P *ᵥ x) + x ⬝ᵥ (c.P *ᵥ G.step x w) ≤
      -(c.alpha * quadForm c.P x) + c.kappa * (w ⬝ᵥ w) := by
  have := h.1.nonneg (Sum.elim x w)
  rw [quadForm_ctInvMatrix] at this
  linarith

end Field

/-- The certificate cast from `ℚ` to `ℝ`. -/
def castRat (c : CTInvariantEllipsoidCert σ ι β ℚ) : CTInvariantEllipsoidCert σ ι β ℝ :=
  ⟨c.P.map Rat.cast, c.alpha, c.kappa, c.mu, c.L.map Rat.cast, fun i => (c.D i : ℝ),
    fun j i => (c.H j i : ℝ), fun j => (c.b2 j : ℝ), fun j => (c.Lb j).map Rat.cast,
    fun j i => (c.Db j i : ℝ)⟩

omit [Fintype β] in
/-- A certificate checked over `ℚ` is valid over `ℝ` after casting. -/
theorem Valid.map_rat {G : StateSpace ℚ σ ι ι} {c : CTInvariantEllipsoidCert σ ι β ℚ}
    (h : c.Valid G) : c.castRat.Valid G.castRat := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · have := h1.map_rat (K := ℝ)
    convert this using 1
    · ext (i | i) (j | j) <;>
        simp [ctInvMatrix, CTInvariantEllipsoidCert.castRat, StateSpace.castRat,
          Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply,
          apply_ite (Rat.cast : ℚ → ℝ)]
    · rfl
    · rfl
  · simp only [castRat]
    exact_mod_cast h2
  · simp only [castRat]
    exact_mod_cast h3
  · obtain ⟨hb, hN⟩ := h4 j
    refine ⟨by simp only [castRat]; exact_mod_cast hb, ?_⟩
    have := hN.map_rat (K := ℝ)
    convert this using 1
    · ext (i | i) (k | k) <;> simp [limitMatrix, CTInvariantEllipsoidCert.castRat]
    · rfl
    · rfl

section Real

variable {G : ContLTI σ ι ι} {c : CTInvariantEllipsoidCert σ ι β ℝ}

omit [Fintype β] in
/-- **The ellipsoid is invariant**: along a motion `ẋ = A x + B w` with `|w(t)|² ≤ μ` for
every `t`, `V(x(0)) ≤ 1` gives `V(x(t)) ≤ 1` for every `t ≥ 0`. -/
theorem Valid.inv (h : c.Valid G) {w : ℝ → ι → ℝ} {x : ℝ → σ → ℝ} (hx : G.IsSolution w x)
    (hw : ∀ t, w t ⬝ᵥ w t ≤ c.mu) (h0 : quadForm c.P (x 0) ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    quadForm c.P (x t) ≤ 1 := by
  set g := fun r => Real.exp (r * c.alpha) * (quadForm c.P (x r) - 1)
  have hg : ∀ r, HasDerivAt g (Real.exp (r * c.alpha) * c.alpha * (quadForm c.P (x r) - 1) +
      Real.exp (r * c.alpha) * (G.step (x r) (w r) ⬝ᵥ (c.P *ᵥ x r) +
        x r ⬝ᵥ (c.P *ᵥ G.step (x r) (w r)))) r := fun r =>
    ((hasDerivAt_mul_const c.alpha).exp).mul ((hasDerivAt_quadForm c.P (hx r)).sub_const 1)
  have hanti : Antitone g :=
    antitone_of_hasDerivAt_nonpos hg fun r => by
      have hd := h.deriv_le (x r) (w r)
      have hk := mul_le_mul_of_nonneg_left (hw r) h.2.1
      have he := Real.exp_pos (r * c.alpha)
      simp only [Pi.zero_apply]
      nlinarith [mul_le_mul_of_nonneg_left hd he.le, h.2.2.1]
  have := hanti ht
  simp only [g, zero_mul, Real.exp_zero, one_mul] at this
  have he := Real.exp_pos (t * c.alpha)
  nlinarith

omit [Fintype β] in
/-- **The limits hold for every `t ≥ 0`**: under the same conditions,
`(h_j · x(t))² ≤ b_j²`. -/
theorem Valid.limit_le (h : c.Valid G) {w : ℝ → ι → ℝ} {x : ℝ → σ → ℝ}
    (hx : G.IsSolution w x) (hw : ∀ t, w t ⬝ᵥ w t ≤ c.mu) (h0 : quadForm c.P (x 0) ≤ 1)
    (j : β) {t : ℝ} (ht : 0 ≤ t) : (c.H j ⬝ᵥ x t) ^ 2 ≤ c.b2 j := by
  obtain ⟨hb, hN⟩ := h.2.2.2 j
  have h1 := sq_le_of_limitMatrix hN hb (x t)
  have h2 := h.inv hx hw h0 ht
  nlinarith [mul_le_mul_of_nonneg_left h2 hb.le]

omit [Fintype β] in
/-- **The limits hold from every start in the hull of a few**: if every point of `S` is in the
ellipsoid, the conclusion of `Valid.limit_le` holds from every `x(0)` in the convex hull of
`S`. -/
theorem Valid.limit_le_of_mem_convexHull (h : c.Valid G) {S : Set (σ → ℝ)}
    (hS : ∀ s ∈ S, quadForm c.P s ≤ 1) {w : ℝ → ι → ℝ} {x : ℝ → σ → ℝ}
    (hx : G.IsSolution w x) (hw : ∀ t, w t ⬝ᵥ w t ≤ c.mu) (h0 : x 0 ∈ convexHull ℝ S)
    (j : β) {t : ℝ} (ht : 0 ≤ t) : (c.H j ⬝ᵥ x t) ^ 2 ≤ c.b2 j :=
  h.limit_le hx hw (quadForm_le_of_mem_convexHull
    (quadForm_nonneg_of_limitMatrix (h.2.2.2 j).2) hS h0) j ht

omit [Fintype β] in
/-- **Decay without disturbance**: `V(x(t)) ≤ e^{−αt} V(x(0))` for `t ≥ 0`. -/
theorem Valid.decay (h : c.Valid G) {x : ℝ → σ → ℝ} (hx : G.IsSolution (fun _ => 0) x)
    {t : ℝ} (ht : 0 ≤ t) :
    quadForm c.P (x t) ≤ Real.exp (-(t * c.alpha)) * quadForm c.P (x 0) := by
  set g := fun r => Real.exp (r * c.alpha) * quadForm c.P (x r)
  have hg : ∀ r, HasDerivAt g (Real.exp (r * c.alpha) * c.alpha * quadForm c.P (x r) +
      Real.exp (r * c.alpha) * (G.step (x r) 0 ⬝ᵥ (c.P *ᵥ x r) +
        x r ⬝ᵥ (c.P *ᵥ G.step (x r) 0))) r := fun r =>
    ((hasDerivAt_mul_const c.alpha).exp).mul (hasDerivAt_quadForm c.P (hx r))
  have hanti : Antitone g :=
    antitone_of_hasDerivAt_nonpos hg fun r => by
      have hd := h.deriv_le (x r) (0 : ι → ℝ)
      simp only [dotProduct_zero, mul_zero, add_zero] at hd
      have he := Real.exp_pos (r * c.alpha)
      simp only [Pi.zero_apply]
      nlinarith [mul_le_mul_of_nonneg_left hd he.le]
  have := hanti ht
  simp only [g, zero_mul, Real.exp_zero, one_mul] at this
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact this

end Real

end CTInvariantEllipsoidCert

end StateSpace

/-! ### The checker's definitions are the model's -/

namespace CTInvariantEllipsoidCertQ

variable {n m k : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : CTInvariantEllipsoidCertQ n m k) :
    StateSpace.CTInvariantEllipsoidCert (Fin n) (Fin m) (Fin k) ℚ :=
  ⟨c.P, c.alpha, c.kappa, c.mu, c.L, c.D, c.H, c.b2, c.Lb, c.Db⟩

/-- **The checker's invariance matrix is `StateSpace.ctInvMatrix`.** -/
theorem ctInvMatrix_eq (G : DLTIQ n m m) (P : Fin n → Fin n → ℚ) (alpha kappa : ℚ) :
    ctInvMatrix G P alpha kappa = MatQ.ofMat (StateSpace.ctInvMatrix G.toDLTI P alpha kappa) := by
  simp only [ctInvMatrix, MatQ.mul_eq, MatQ.transpose_eq, MatQ.add_eq, MatQ.sub_eq,
    MatQ.neg_eq, MatQ.smul_eq, MatQ.one_eq, MatQ.fromBlocks_eq]
  rfl

/-- **The checker's validity is the model's.** -/
theorem valid_iff {G : DLTIQ n m m} {c : CTInvariantEllipsoidCertQ n m k} :
    c.Valid G ↔ c.toCert.Valid G.toDLTI := by
  simp only [Valid, StateSpace.CTInvariantEllipsoidCert.Valid, toCert, ctInvMatrix_eq,
    InvariantEllipsoidCertQ.limitMatrix_eq, MatQ.psdCert_iff]

end CTInvariantEllipsoidCertQ

end Englib
