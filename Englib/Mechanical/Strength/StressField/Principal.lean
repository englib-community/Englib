/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Strength.StressField.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Principal stresses in three dimensions, tested without square roots

The greatest normal stress over all planes, and the greatest shear stress over all pairs of
orthogonal directions, compared with a limit by polynomials of the six stress components.

## Main definitions

* `StressField.Stress.onPlane`: the component along `n` of the stress on the plane with normal `t`.
* `StressField.IsUnit3`: a vector of length 1.

## Main statements

* `StressField.Stress.normal_le_iff`: **every normal stress is at most `b`** exactly when three
  polynomials are not negative.
* `StressField.Stress.shear_le_iff`: **twice every shear stress is at most `b`** exactly when two
  polynomial tests hold.

## Implementation notes

Both go through the principal stresses `λ₁, λ₂, λ₃` (the eigenvalues of the stress tensor): a
polynomial with three real roots has no positive root exactly when its coefficients are not
negative.

## Tags

principal stress, Tresca, maximum shear stress, characteristic polynomial

## Summary

- Contents: greatest normal and shear stress in three dimensions
- Results: **exact tests without square roots or eigenvalues**

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib

namespace StressField

open Matrix

/-- A vector of three coordinates with length 1: a direction, or the normal of a plane. -/
def IsUnit3 (n : Fin 3 → ℝ) : Prop := n ⬝ᵥ n = 1

namespace Stress

variable (s : Stress ℝ)

/-- The stress tensor as a symmetric matrix. -/
def mat : Matrix (Fin 3) (Fin 3) ℝ := !![s.xx, s.xy, s.xz; s.xy, s.yy, s.yz; s.xz, s.yz, s.zz]

/-- The component along `n` of the force per unit area on the plane with unit normal `t`: the
normal stress of the plane when `n = t`, a shear stress when `n` is orthogonal to `t`. -/
def onPlane (n t : Fin 3 → ℝ) : ℝ := n ⬝ᵥ (s.mat *ᵥ t)

/-- The square of the von Mises stress. -/
def misesSq : ℝ :=
  s.xx ^ 2 + s.yy ^ 2 + s.zz ^ 2 - s.xx * s.yy - s.yy * s.zz - s.zz * s.xx +
    3 * (s.xy ^ 2 + s.yz ^ 2 + s.xz ^ 2)

/-- The determinant of the stress tensor. -/
def det : ℝ :=
  s.xx * (s.yy * s.zz - s.yz ^ 2) - s.xy * (s.xy * s.zz - s.yz * s.xz) +
    s.xz * (s.xy * s.yz - s.yy * s.xz)

/-- The sum of the second-order principal minors of the stress tensor. -/
def minors : ℝ :=
  s.xx * s.yy + s.yy * s.zz + s.zz * s.xx - (s.xy ^ 2 + s.yz ^ 2 + s.xz ^ 2)

/-- The determinant of `3 s − (trace of s) I`, which is 27 times the third invariant `J₃` of the
deviatoric stress. -/
def dev3Det : ℝ :=
  let t := s.xx + s.yy + s.zz
  det ⟨3 * s.xx - t, 3 * s.yy - t, 3 * s.zz - t, 3 * s.xy, 3 * s.yz, 3 * s.xz⟩

theorem onPlane_eq (n t : Fin 3 → ℝ) :
    s.onPlane n t = s.xx * (n 0 * t 0) + s.yy * (n 1 * t 1) + s.zz * (n 2 * t 2) +
      s.xy * (n 0 * t 1 + n 1 * t 0) + s.yz * (n 1 * t 2 + n 2 * t 1) +
      s.xz * (n 0 * t 2 + n 2 * t 0) := by
  simp only [onPlane, mat, dotProduct, mulVec, Fin.sum_univ_three, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val, cons_val_fin_one]
  ring

/-- The principal stresses `l` and directions (the columns of `U`), with the three invariants. -/
theorem exists_principal : ∃ (l : Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ),
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ s.mat = U * diagonal l * Uᵀ ∧
    s.xx + s.yy + s.zz = l 0 + l 1 + l 2 ∧
    s.minors = l 0 * l 1 + l 1 * l 2 + l 2 * l 0 ∧ s.det = l 0 * l 1 * l 2 := by
  have hA : s.mat.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
  set l := hA.eigenvalues with hl
  set U : Matrix (Fin 3) (Fin 3) ℝ := hA.eigenvectorUnitary.val with hU
  have h1 : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have h2 : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.property
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have h3 : s.mat = U * diagonal l * Uᵀ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this
  have hdet : ∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - s.mat).det =
      (x - l 0) * (x - l 1) * (x - l 2) := by
    intro x
    have : x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - s.mat = U * diagonal (fun i => x - l i) * Uᵀ := by
      have hd : diagonal (fun i => x - l i) = x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - diagonal l := by
        ext i j
        by_cases h : i = j <;> simp [h, diagonal]
      rw [hd, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, h1, ← h3]
    rw [this, det_mul, det_mul, det_diagonal, Fin.prod_univ_three, mul_right_comm, ← det_mul, h1,
      det_one, one_mul]
  have hx : ∀ x : ℝ, x ^ 3 - (s.xx + s.yy + s.zz) * x ^ 2 + s.minors * x - s.det =
      (x - l 0) * (x - l 1) * (x - l 2) := by
    intro x
    rw [← hdet x, det_fin_three]
    simp [mat, minors, det]
    ring
  have h0 := hx 0
  have hp := hx 1
  have hm := hx (-1)
  exact ⟨l, U, h1, h2, h3, by linarith, by linarith, by linarith⟩

/-- Three real numbers are all at least 0 exactly when their sum, the sum of their products by
pairs and their product are. -/
theorem nonneg3_iff (x y z : ℝ) : (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ↔
    0 ≤ x + y + z ∧ 0 ≤ x * y + y * z + z * x ∧ 0 ≤ x * y * z := by
  constructor
  · rintro ⟨hx, hy, hz⟩
    exact ⟨by positivity, by positivity, by positivity⟩
  · rintro ⟨h1, h2, h3⟩
    have key : ∀ w : ℝ, (w - x) * (w - y) * (w - z) = 0 → 0 ≤ w := by
      intro w hw
      by_contra h
      have h' : 0 < -w := by linarith [not_le.mp h]
      nlinarith [pow_pos h' 3, mul_nonneg h1 (sq_nonneg w), mul_nonneg h2 h'.le]
    exact ⟨key x (by ring), key y (by ring), key z (by ring)⟩

section Diagonal

variable {s} {l : Fin 3 → ℝ} {U : Matrix (Fin 3) (Fin 3) ℝ}

theorem onPlane_diag (h : s.mat = U * diagonal l * Uᵀ) (n t : Fin 3 → ℝ) :
    s.onPlane n t = ∑ i, l i * ((Uᵀ *ᵥ n) i * (Uᵀ *ᵥ t) i) := by
  rw [onPlane, h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_turn (h : U * Uᵀ = 1) (n t : Fin 3 → ℝ) :
    (Uᵀ *ᵥ n) ⬝ᵥ (Uᵀ *ᵥ t) = n ⬝ᵥ t := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h, one_mulVec]

/-- Every normal stress is at most `b` exactly when the principal stresses are. -/
theorem normal_le_iff_principal (h : s.mat = U * diagonal l * Uᵀ) (h1 : U * Uᵀ = 1)
    (h2 : Uᵀ * U = 1) (b : ℝ) :
    (∀ n, IsUnit3 n → s.onPlane n n ≤ b) ↔ ∀ i, l i ≤ b := by
  constructor
  · intro H i
    have hu : Uᵀ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [mulVec_mulVec, h2, one_mulVec]
    have := H (U *ᵥ Pi.single i 1) (by
      rw [IsUnit3, ← dot_turn h1, hu]; simp)
    rw [onPlane_diag h, hu] at this
    simpa [Pi.single_apply] using this
  · intro H n hn
    rw [onPlane_diag h]
    have h3 := dot_turn h1 n n
    rw [hn] at h3
    calc ∑ i, l i * ((Uᵀ *ᵥ n) i * (Uᵀ *ᵥ n) i)
        ≤ ∑ i, b * ((Uᵀ *ᵥ n) i * (Uᵀ *ᵥ n) i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (H i) (mul_self_nonneg _)
      _ = b := by rw [← Finset.mul_sum]; simp only [dotProduct] at h3; rw [h3, mul_one]

/-- Twice every shear stress is at most `b` exactly when the differences of the principal stresses
are. -/
theorem shear_le_iff_principal (h : s.mat = U * diagonal l * Uᵀ) (h1 : U * Uᵀ = 1)
    (h2 : Uᵀ * U = 1) (b : ℝ) :
    (∀ n t, IsUnit3 n → IsUnit3 t → n ⬝ᵥ t = 0 → 2 * |s.onPlane n t| ≤ b) ↔
      0 ≤ b ∧ ∀ i j, l i - l j ≤ b := by
  constructor
  · intro H
    have hb : 0 ≤ b := by
      have := H (Pi.single 0 1) (Pi.single 1 1) (by simp [IsUnit3]) (by simp [IsUnit3]) (by simp)
      exact le_trans (by positivity) this
    refine ⟨hb, fun i j => ?_⟩
    by_cases hij : i = j
    · simpa [hij] using hb
    set r : ℝ := √2 / 2 with hr
    have hr2 : r * r = 1 / 2 := by
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      rw [hr]; linarith [this]
    let p : Fin 3 → ℝ := fun k => if k = i then r else if k = j then r else 0
    let q : Fin 3 → ℝ := fun k => if k = i then r else if k = j then -r else 0
    have hu : ∀ w : Fin 3 → ℝ, Uᵀ *ᵥ (U *ᵥ w) = w := fun w => by
      rw [mulVec_mulVec, h2, one_mulVec]
    have hsum : ∀ f : Fin 3 → ℝ, (∀ k, k ≠ i → k ≠ j → f k = 0) → ∑ k, f k = f i + f j :=
      fun f hf => by
        rw [← Finset.sum_subset (Finset.subset_univ {i, j}) (fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact hf k hk.1 hk.2), Finset.sum_pair hij]
    have hji : j ≠ i := fun e => hij e.symm
    have hp : IsUnit3 (U *ᵥ p) := by
      rw [IsUnit3, ← dot_turn h1, hu, dotProduct, hsum _ (fun k a b => by simp [p, a, b])]
      simp only [p, ite_true, ite_eq_right hji]; linarith
    have hq : IsUnit3 (U *ᵥ q) := by
      rw [IsUnit3, ← dot_turn h1, hu, dotProduct, hsum _ (fun k a b => by simp [q, a, b])]
      simp only [q, ite_true, ite_eq_right hji]; linarith
    have hpq : (U *ᵥ p) ⬝ᵥ (U *ᵥ q) = 0 := by
      rw [← dot_turn h1, hu, hu, dotProduct, hsum _ (fun k a b => by simp [p, a, b])]
      simp only [p, q, ite_true, ite_eq_right hji]; linarith
    have := H _ _ hp hq hpq
    rw [onPlane_diag h, hu, hu, hsum _ (fun k a b => by simp [p, a, b])] at this
    simp only [p, q, ite_true, ite_eq_right hji] at this
    have e : l i * (r * r) + l j * (r * -r) = (l i - l j) / 2 := by
      linear_combination (l i - l j) * hr2
    rw [e] at this
    linarith [le_abs_self ((l i - l j) / 2)]
  · rintro ⟨hb, H⟩ n t hn ht hnt
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, |l i - c| ≤ b / 2 := by
      refine ⟨(max (l 0) (max (l 1) (l 2)) + min (l 0) (min (l 1) (l 2))) / 2, fun i => ?_⟩
      have a01 := H 0 1; have a10 := H 1 0; have a02 := H 0 2
      have a20 := H 2 0; have a12 := H 1 2; have a21 := H 2 1
      rw [abs_le]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        rcases max_cases (l 1) (l 2) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases min_cases (l 1) (l 2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rw [e1, e2] <;> constructor <;>
        rcases max_cases (l 0) (l 1) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
        rcases max_cases (l 0) (l 2) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
        rcases min_cases (l 0) (l 1) with ⟨e5, _⟩ | ⟨e5, _⟩ <;>
        rcases min_cases (l 0) (l 2) with ⟨e6, _⟩ | ⟨e6, _⟩ <;>
        simp only [e3, e4, e5, e6] <;> linarith
    set p := Uᵀ *ᵥ n
    set q := Uᵀ *ᵥ t
    have h3 : ∑ i, p i * p i = 1 := (dot_turn h1 n n).trans hn
    have h4 : ∑ i, q i * q i = 1 := (dot_turn h1 t t).trans ht
    have h5 : ∑ i, p i * q i = 0 := (dot_turn h1 n t).trans hnt
    have e : s.onPlane n t = ∑ i, (l i - c) * (p i * q i) := by
      rw [onPlane_diag h]
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h5, mul_zero, sub_zero]
      rfl
    have : |s.onPlane n t| ≤ ∑ i, b / 2 * ((p i * p i + q i * q i) / 2) := by
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      refine mul_le_mul (hc i) ?_ (abs_nonneg _) (by linarith)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (p i - q i), sq_nonneg (p i + q i)]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, h3, h4] at this
    linarith

end Diagonal

/-- **Every normal stress, on every plane, is at most `b`** exactly when the three coefficients of
the characteristic polynomial of `b I − s` are not negative. -/
theorem normal_le_iff (b : ℝ) :
    (∀ n, IsUnit3 n → s.onPlane n n ≤ b) ↔
      0 ≤ (b - s.xx) + (b - s.yy) + (b - s.zz) ∧
      0 ≤ (b - s.xx) * (b - s.yy) + (b - s.yy) * (b - s.zz) + (b - s.zz) * (b - s.xx) -
        (s.xy ^ 2 + s.yz ^ 2 + s.xz ^ 2) ∧
      0 ≤ det ⟨b - s.xx, b - s.yy, b - s.zz, -s.xy, -s.yz, -s.xz⟩ := by
  obtain ⟨l, U, h1, h2, h3, i1, i2, i3⟩ := s.exists_principal
  rw [normal_le_iff_principal h3 h1 h2]
  have hall : (∀ i, l i ≤ b) ↔ 0 ≤ b - l 0 ∧ 0 ≤ b - l 1 ∧ 0 ≤ b - l 2 := by
    simp only [Fin.forall_fin_succ, sub_nonneg]
    simp
  rw [hall, nonneg3_iff]
  have e1 : b - l 0 + (b - l 1) + (b - l 2) = (b - s.xx) + (b - s.yy) + (b - s.zz) := by linarith
  have e2 : (b - l 0) * (b - l 1) + (b - l 1) * (b - l 2) + (b - l 2) * (b - l 0) =
      (b - s.xx) * (b - s.yy) + (b - s.yy) * (b - s.zz) + (b - s.zz) * (b - s.xx) -
        (s.xy ^ 2 + s.yz ^ 2 + s.xz ^ 2) := by
    unfold minors at i2
    linear_combination -i2 + 2 * b * i1
  have e3 : (b - l 0) * (b - l 1) * (b - l 2) =
      det ⟨b - s.xx, b - s.yy, b - s.zz, -s.xy, -s.yz, -s.xz⟩ := by
    unfold minors at i2
    unfold det at i3 ⊢
    linear_combination i3 - b * i2 + b ^ 2 * i1
  rw [e1, e2, e3]

theorem misesSq_nonneg : 0 ≤ s.misesSq := by
  unfold misesSq
  nlinarith [sq_nonneg (s.xx - s.yy), sq_nonneg (s.yy - s.zz), sq_nonneg (s.zz - s.xx),
    sq_nonneg s.xy, sq_nonneg s.yz, sq_nonneg s.xz]

/-- **Twice every shear stress is at most `b`** (`b ≥ 0`), that is, the greatest and the least
principal stress differ by at most `b`, exactly when these two polynomial tests hold. -/
theorem shear_le_iff (b : ℝ) :
    (∀ n t, IsUnit3 n → IsUnit3 t → n ⬝ᵥ t = 0 → 2 * |s.onPlane n t| ≤ b) ↔
      0 ≤ b ∧ s.misesSq ≤ b ^ 2 ∧
        0 ≤ (3 * b ^ 2 - 4 * s.misesSq) * (3 * b ^ 2 - s.misesSq) ^ 2 + s.dev3Det ^ 2 := by
  obtain ⟨l, U, h1, h2, h3, i1, i2, i3⟩ := s.exists_principal
  rw [shear_le_iff_principal h3 h1 h2]
  refine and_congr_right fun hb => ?_
  have hall : (∀ i j, l i - l j ≤ b) ↔ 0 ≤ b ^ 2 - (l 0 - l 1) ^ 2 ∧ 0 ≤ b ^ 2 - (l 1 - l 2) ^ 2 ∧
      0 ≤ b ^ 2 - (l 2 - l 0) ^ 2 := by
    constructor
    · intro H
      refine ⟨?_, ?_, ?_⟩ <;> rw [sub_nonneg] <;> apply sq_le_sq'
      · linarith [H 1 0]
      · exact H 0 1
      · linarith [H 2 1]
      · exact H 1 2
      · linarith [H 0 2]
      · exact H 2 0
    · rintro ⟨a, c, d⟩ i j
      have a' := abs_le_of_sq_le_sq' (sub_nonneg.mp a) hb
      have c' := abs_le_of_sq_le_sq' (sub_nonneg.mp c) hb
      have d' := abs_le_of_sq_le_sq' (sub_nonneg.mp d) hb
      fin_cases i <;> fin_cases j <;> simp <;> linarith [a'.1, a'.2, c'.1, c'.2, d'.1, d'.2]
  have eQ : s.misesSq = (l 0 + l 1 + l 2) ^ 2 - 3 * (l 0 * l 1 + l 1 * l 2 + l 2 * l 0) := by
    rw [← i1, ← i2]; unfold misesSq minors; ring
  have eW : s.dev3Det = 27 * (l 0 * l 1 * l 2) - 9 * (l 0 + l 1 + l 2) *
      (l 0 * l 1 + l 1 * l 2 + l 2 * l 0) + 2 * (l 0 + l 1 + l 2) ^ 3 := by
    rw [← i1, ← i2, ← i3]; unfold dev3Det minors det; ring
  have hQ := s.misesSq_nonneg
  set A := b ^ 2 with hA
  have hA0 : 0 ≤ A := sq_nonneg b
  rw [hall, nonneg3_iff]
  have e1 : A - (l 0 - l 1) ^ 2 + (A - (l 1 - l 2) ^ 2) + (A - (l 2 - l 0) ^ 2) =
      3 * A - 2 * s.misesSq := by rw [eQ]; ring
  have e2 : (A - (l 0 - l 1) ^ 2) * (A - (l 1 - l 2) ^ 2) +
      (A - (l 1 - l 2) ^ 2) * (A - (l 2 - l 0) ^ 2) +
      (A - (l 2 - l 0) ^ 2) * (A - (l 0 - l 1) ^ 2) =
      (3 * A - s.misesSq) * (A - s.misesSq) := by rw [eQ]; ring
  have e3 : 27 * ((A - (l 0 - l 1) ^ 2) * (A - (l 1 - l 2) ^ 2) * (A - (l 2 - l 0) ^ 2)) =
      (3 * A - 4 * s.misesSq) * (3 * A - s.misesSq) ^ 2 + s.dev3Det ^ 2 := by
    rw [eQ, eW]; ring
  rw [e1, e2, ← e3]
  constructor
  · rintro ⟨g1, g2, g3⟩
    refine ⟨?_, by linarith⟩
    by_contra hc
    have hc := not_le.mp hc
    rcases eq_or_lt_of_le hA0 with h0 | h0
    · linarith
    · nlinarith
  · rintro ⟨g1, g3⟩
    exact ⟨by linarith, mul_nonneg (by linarith) (by linarith), by linarith⟩

end Stress

end StressField

end Englib
