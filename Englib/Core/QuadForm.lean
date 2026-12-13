/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Quadratic forms and exact positive-semidefiniteness certificates

Quadratic forms `xᵀ P x` appear throughout engineering: Lyapunov functions
in control, kinetic and strain energy in mechanics. Certificates need to show
that certain matrices are positive semidefinite. Over `ℚ` this is done exactly
with an `LDLᵀ` factorisation with a nonnegative diagonal:
`xᵀ (L D Lᵀ) x = Σᵢ Dᵢ (Lᵀ x)ᵢ² ≥ 0`.

## Main definitions

* `quadForm P x = xᵀ P x`.
* `PSDCert M L D`: `M = L · diag D · Lᵀ` and `D ≥ 0` (decidable).

## Main statements

* `quadForm_mulVec`: `(A x)ᵀ P (A x) = xᵀ (Aᵀ P A) x`.
* `PSDCert.nonneg`: then `xᵀ M x ≥ 0` for every `x`.
* `PSDCert.map_rat`: a certificate over `ℚ` is one over any
  ordered field, e.g. `ℝ`, after casting every entry.
* `PSDCert.transpose_eq`: a certified matrix is symmetric.
* `sq_le_inv_mul_quadForm`: `xᵢ² ≤ (P⁻¹)ᵢᵢ · xᵀ P x`, the tightest bound on one
  component given the value of the quadratic form.
* `quadForm_sub`, `quadForm_smul`, `quadForm_one`,
  `quadForm_ldl`: algebra of quadratic forms.

## Implementation notes

`L` need not be triangular and `M` need not be symmetric: any factorisation
with a nonnegative diagonal is a proof. Used by `Englib.Core.Dynamics.Lyapunov`
and `Englib.Mechanical.Vibration`.

## Tags

positive semidefinite, LDL factorisation, quadratic form, certificate

## Summary

- Listed as: `Core.QuadForm`, `Core.QuadForm.Deriv`, `Core.QuadForm.Convex`
- Contents: quadratic forms, exact positive-semidefiniteness certificates (`LDLᵀ`), derivatives
  along trajectories, convexity
- Results: transfer from `ℚ` to `ℝ`; **bound on one component** `xᵢ² ≤ (P⁻¹)ᵢᵢ xᵀPx`; a bound `xᵀPx
  ≤ c` at a few points **holds on their convex hull**
-/

@[expose] public section

open Matrix Finset

namespace Englib

section Ring

variable {R : Type} [CommRing R] {σ : Type} [Fintype σ]

/-- Quadratic form `xᵀ P x`. -/
def quadForm (P : Matrix σ σ R) (x : σ → R) : R := x ⬝ᵥ (P *ᵥ x)

/-- `(A x)ᵀ P (A x) = xᵀ (Aᵀ P A) x`. -/
theorem quadForm_mulVec (A P : Matrix σ σ R) (x : σ → R) :
    quadForm P (A *ᵥ x) = quadForm (Aᵀ * P * A) x := by
  simp only [quadForm, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end Ring

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
theorem quadForm_sub (M N : Matrix σ σ K) (x : σ → K) :
    quadForm (M - N) x = quadForm M x - quadForm N x := by
  simp only [quadForm, sub_mulVec, dotProduct_sub]

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
theorem quadForm_smul (c : K) (M : Matrix σ σ K) (x : σ → K) :
    quadForm (c • M) x = c * quadForm M x := by
  simp only [quadForm, smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem quadForm_one (x : σ → K) : quadForm (1 : Matrix σ σ K) x = x ⬝ᵥ x := by
  simp [quadForm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `xᵀ (L D Lᵀ) x = Σᵢ Dᵢ (Lᵀ x)ᵢ²`. -/
theorem quadForm_ldl (L : Matrix σ σ K) (D : σ → K) (x : σ → K) :
    quadForm (L * diagonal D * Lᵀ) x = ∑ i, D i * (Lᵀ *ᵥ x) i ^ 2 := by
  unfold quadForm
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An `LDLᵀ` certificate that `M` is positive semidefinite. -/
def PSDCert (M L : Matrix σ σ K) (D : σ → K) : Prop :=
  M = L * diagonal D * Lᵀ ∧ ∀ i, 0 ≤ D i

instance (M L : Matrix σ σ K) (D : σ → K) : Decidable (PSDCert M L D) :=
  by unfold PSDCert; infer_instance

theorem PSDCert.nonneg {M L : Matrix σ σ K} {D : σ → K} (h : PSDCert M L D) (x : σ → K) :
    0 ≤ quadForm M x := by
  rw [h.1, quadForm_ldl]
  exact sum_nonneg fun i _ => mul_nonneg (h.2 i) (sq_nonneg _)

/-- Casting a rational certificate entrywise gives a certificate over `K`. -/
theorem PSDCert.map_rat {M L : Matrix σ σ ℚ} {D : σ → ℚ} (h : PSDCert M L D) :
    PSDCert (M.map (Rat.cast : ℚ → K)) (L.map Rat.cast) (fun i => (D i : K)) := by
  refine ⟨?_, fun i => Rat.cast_nonneg.2 (h.2 i)⟩
  have e := congrArg (RingHom.mapMatrix (Rat.castHom K)) h.1
  simpa [RingHom.map_mul, diagonal_map, transpose_map] using e

omit [IsStrictOrderedRing K] in
/-- A matrix with an `LDLᵀ` certificate is symmetric: `Mᵀ = M`. -/
theorem PSDCert.transpose_eq {M L : Matrix σ σ K} {D : σ → K} (h : PSDCert M L D) : Mᵀ = M := by
  rw [h.1]
  simp [transpose_mul, Matrix.mul_assoc]

omit [IsStrictOrderedRing K] in
/-- If `P` is positive semidefinite and `P G = 1`, the diagonal of `G = P⁻¹` is nonnegative:
`Gᵢᵢ = gᵀ P g` for `g` the `i`-th column of `G`. -/
theorem inv_diag_nonneg {P G : Matrix σ σ K} (hpsd : ∀ z, 0 ≤ quadForm P z) (hG : P * G = 1)
    (i : σ) : 0 ≤ G i i := by
  simpa [quadForm, mulVec, dotProduct, ← Matrix.mul_apply, hG, Matrix.one_apply] using
    hpsd (fun j => G j i)

/-- **Tight bound on one component**: if `P` is symmetric and positive semidefinite and
`P G = 1` (so `G = P⁻¹`), then `xᵢ² ≤ Gᵢᵢ · xᵀ P x`. This is the smallest bound of the form
`xᵢ² ≤ c · xᵀ P x` (equality for `x` the `i`-th column of `G`); it never exceeds the bound
`xᵀ P x / ε` from `P ≥ ε I`, and is usually much smaller for the states that `P` weighs
heavily. -/
theorem sq_le_inv_mul_quadForm {P G : Matrix σ σ K} (hsymm : Pᵀ = P)
    (hpsd : ∀ z, 0 ≤ quadForm P z) (hG : P * G = 1) (x : σ → K) (i : σ) :
    x i ^ 2 ≤ G i i * quadForm P x := by
  set g : σ → K := fun j => G j i
  have hg : P *ᵥ g = Pi.single i 1 := by
    ext r
    change ∑ j, P r j * G j i = _
    rw [← Matrix.mul_apply, hG]
    by_cases hr : r = i
    · subst hr; simp
    · simp [hr, Matrix.one_apply_ne hr]
  have hxg : x ⬝ᵥ (P *ᵥ g) = x i := by rw [hg, dotProduct_single_one]
  have hgx : g ⬝ᵥ (P *ᵥ x) = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, hg, single_one_dotProduct]
  have hgg : g ⬝ᵥ (P *ᵥ g) = G i i := by rw [hg, dotProduct_single_one]
  -- `V(a x + b g) = a² V(x) + 2 a b xᵢ + b² Gᵢᵢ`
  have expand : ∀ a b : K,
      quadForm P (a • x + b • g) = a ^ 2 * quadForm P x + 2 * a * b * x i + b ^ 2 * G i i := by
    intro a b
    simp only [quadForm, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hxg, hgx, hgg]
    ring
  have hGi : 0 ≤ G i i := hgg ▸ hpsd g
  have h1 := expand (G i i) (-x i)
  have h1' := hpsd (G i i • x + (-x i) • g)
  rcases hGi.lt_or_eq with hpos | hzero
  · nlinarith
  · by_contra hlt
    rw [← hzero, zero_mul, not_le] at hlt
    have hx : x i ≠ 0 := fun e => by simp [e] at hlt
    set V := quadForm P x
    have h2 := expand 1 (-(V + 1) / (2 * x i))
    have h2' := hpsd ((1 : K) • x + (-(V + 1) / (2 * x i)) • g)
    rw [← hzero] at h2
    have e : 2 * 1 * (-(V + 1) / (2 * x i)) * x i = -(V + 1) := by field_simp
    rw [e] at h2
    linarith

end Englib
