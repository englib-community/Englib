/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.CentralDifference.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.Fin

/-!
# A stable time step for explicit dynamics (central differences)

Explicit finite element programs (crash, impact, wave propagation) integrate `M ü + K u = 0` with
the central difference scheme `M (uₙ₊₁ − 2 uₙ + uₙ₋₁) + Δt² K uₙ = 0`, with lumped (diagonal)
masses so that each step needs no solve. The step must be small enough: above `2 / ω_max`, with
`ω_max` the highest natural frequency of the mesh, the solution grows without bound.

This module proves the stability exactly, without computing any frequency:

* **The scheme conserves an energy** (`energy_step`): for symmetric `M` and `K`,
  `E = (uₙ₊₁ − uₙ)ᵀ (M − Δt² K / 4) (uₙ₊₁ − uₙ) + (Δt² / 4) (uₙ₊₁ + uₙ)ᵀ K (uₙ₊₁ + uₙ)` is the
  same at every step.
* **If `xᵀ K x ≤ Λ xᵀ M x` for every `x` and `Δt² Λ < 4`**, and `K` is positive semidefinite,
  the steps `uₙ₊₁ − uₙ` stay bounded by the starting energy (`increment_bounded`), and every
  natural frequency has `Δt² ω² < 4` (`eigen_le`).
* **A bound `Λ` in one pass over the stiffness** (`quad_le_rowAbs`): with lumped masses `mᵢ`,
  if the sum of the absolute values of row `i` of `K` is at most `Λ mᵢ` for every `i`, then
  `xᵀ K x ≤ Λ Σ mᵢ xᵢ²`. For a uniform mesh of bars it is the exact limit.

## Main statements

* `CentralDiff.energy_step`, `CentralDiff.energy_const`: the conserved energy.
* `CentralDiff.increment_bounded`, `CentralDiff.eigen_le`: stability.
* `CentralDiff.stiff_symm`, `CentralDiff.quad_le_rowAbs`, `CentralDiff.rowAbs_eq`: the matrix
  of the entries, and the row bound the checker computes.

## Summary

- Contents: stability of explicit time steps (central differences, lumped masses): conserved
  discrete energy, a bound on the highest frequency from the rows of the stiffness
- Results: **if `Δt² Σⱼ |Kᵢⱼ| < 4 mᵢ` for every row `i`, the central difference scheme is
  stable**

## Field

400299 (Numerical and computational mathematics not elsewhere classified)
-/

@[expose] public section

namespace Englib

namespace CentralDiff

open Matrix

variable {n : ℕ}

/-- The bilinear form `xᵀ A y`. -/
noncomputable def bil (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ y)

/-- A symmetric matrix gives a symmetric form. -/
theorem bil_comm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (x y : Fin n → ℝ) :
    bil A x y = bil A y x := by
  unfold bil
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

/-- The discrete energy of two successive states `b`, then `a`. -/
noncomputable def energy (M K : Matrix (Fin n) (Fin n) ℝ) (dt : ℝ) (a b : Fin n → ℝ) : ℝ :=
  bil M (a - b) (a - b) - dt ^ 2 / 4 * bil K (a - b) (a - b) + dt ^ 2 / 4 * bil K (a + b) (a + b)

/-- One step of the central difference scheme, from `c` and `b` to `a`:
`M (a − 2 b + c) + Δt² K b = 0`, written `M ((a − b) − (b − c)) + Δt² K b = 0`. -/
def Step (M K : Matrix (Fin n) (Fin n) ℝ) (dt : ℝ) (c b a : Fin n → ℝ) : Prop :=
  M *ᵥ ((a - b) - (b - c)) + dt ^ 2 • (K *ᵥ b) = 0

/-- **The scheme conserves the discrete energy** (symmetric `M` and `K`). -/
theorem energy_step {M K : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hK : K.IsSymm) {dt : ℝ}
    {a b c : Fin n → ℝ} (h : Step M K dt c b a) : energy M K dt a b = energy M K dt b c := by
  have key := congrArg (fun v => (a - c) ⬝ᵥ v) h
  simp only [dotProduct_zero] at key
  have sM : ∀ x y, bil M x y = bil M y x := bil_comm hM
  have sK : ∀ x y, bil K x y = bil K y x := bil_comm hK
  have e1 := sM b a; have e2 := sM c a; have e3 := sM c b
  have e4 := sK b a; have e6 := sK c b
  unfold bil at e1 e2 e3 e4 e6
  unfold energy bil
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_eq_mul] at key ⊢
  simp only [e1, e2, e3, e4, e6] at key ⊢
  linear_combination key

/-- **The energy is the same at every step** of a solution of the scheme. -/
theorem energy_const {M K : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hK : K.IsSymm) {dt : ℝ}
    (u : ℕ → Fin n → ℝ) (hu : ∀ k, Step M K dt (u k) (u (k + 1)) (u (k + 2))) :
    ∀ k, energy M K dt (u (k + 1)) (u k) = energy M K dt (u 1) (u 0) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [energy_step hM hK (hu k), ih]

/-- **Stability**: if `K` is positive semidefinite, `xᵀ K x ≤ Λ xᵀ M x` for every `x` and
`Δt² Λ < 4`, then every step `uₖ₊₁ − uₖ` of a solution has
`(1 − Δt² Λ / 4) (uₖ₊₁ − uₖ)ᵀ M (uₖ₊₁ − uₖ) ≤ E₀`, the starting energy: the steps cannot grow. -/
theorem increment_bounded {M K : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (hpsd : ∀ x, 0 ≤ bil K x x) {Λ : ℝ} (hΛ : ∀ x, bil K x x ≤ Λ * bil M x x) {dt : ℝ}
    (u : ℕ → Fin n → ℝ) (hu : ∀ k, Step M K dt (u k) (u (k + 1)) (u (k + 2))) (k : ℕ) :
    (1 - dt ^ 2 * Λ / 4) * bil M (u (k + 1) - u k) (u (k + 1) - u k) ≤
      energy M K dt (u 1) (u 0) := by
  rw [← energy_const hM hK u hu k, energy]
  have h1 := hΛ (u (k + 1) - u k)
  have h2 := hpsd (u (k + 1) + u k)
  have h3 : 0 ≤ dt ^ 2 / 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_nonneg h3 h2]

/-- **Every natural frequency is within the step's limit**: a mode `K φ = λ M φ` (`φ ≠ 0`,
`M` positive definite) has `λ ≤ Λ`, so `Δt² λ < 4` when `Δt² Λ < 4`. -/
theorem eigen_le {M K : Matrix (Fin n) (Fin n) ℝ} (hMpd : ∀ x, x ≠ 0 → 0 < bil M x x) {Λ : ℝ}
    (hΛ : ∀ x, bil K x x ≤ Λ * bil M x x) {φ : Fin n → ℝ} (hφ : φ ≠ 0) {lam : ℝ}
    (h : K *ᵥ φ = lam • (M *ᵥ φ)) : lam ≤ Λ := by
  have hb : bil K φ φ = lam * bil M φ φ := by
    simp only [bil, h, dotProduct_smul, smul_eq_mul]
  have := hΛ φ
  rw [hb] at this
  exact le_of_mul_le_mul_right this (hMpd φ hφ)

/-! ### The stiffness of the entries, and the checker's row bound -/

/-- The share of one entry at `(a, b)`: its value at `(i, j)`, and at `(j, i)` if `i ≠ j`. -/
noncomputable def part (e : Entry) (a b : Fin n) : ℝ :=
  (if e.1 = a.val ∧ e.2.1 = b.val then (e.2.2 : ℝ) else 0) +
    (if e.1 ≠ e.2.1 ∧ e.2.1 = a.val ∧ e.1 = b.val then (e.2.2 : ℝ) else 0)

/-- **The stiffness matrix of a list of entries** (each standing for both `K i j` and `K j i`). -/
noncomputable def stiff (E : List Entry) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => (E.map fun e => part e a b).sum

/-- The stiffness of the entries is symmetric. -/
theorem stiff_symm (E : List Entry) : (stiff (n := n) E).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => ?_
  simp only [stiff]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  unfold part
  by_cases h1 : e.1 = e.2.1 <;> by_cases h2 : e.1 = a.val <;> by_cases h3 : e.1 = b.val <;>
    by_cases h4 : e.2.1 = a.val <;> by_cases h5 : e.2.1 = b.val <;> simp_all

/-- The diagonal lumped mass matrix. -/
noncomputable def lumped (m : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal m

/-- The lumped mass matrix is symmetric. -/
theorem lumped_symm (m : Fin n → ℝ) : (lumped m).IsSymm := Matrix.isSymm_diagonal m

/-- Its form is `Σ mᵢ xᵢ yᵢ`. -/
theorem bil_lumped (m x y : Fin n → ℝ) : bil (lumped m) x y = ∑ i, x i * (m i * y i) := by
  simp [bil, lumped, dotProduct, Matrix.mulVec_diagonal]

/-- An index of `ℕ` as a coordinate of `x` (0 outside `x`). -/
noncomputable def xe (x : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then x ⟨k, h⟩ else 0

/-- A sum over `Fin n` picking the index `k`. -/
theorem sum_pick (k : ℕ) (f : Fin n → ℝ) :
    ∑ a : Fin n, (if k = a.val then f a else 0) = if h : k < n then f ⟨k, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      have : k ≠ b.val := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    have : k ≠ a.val := fun e => h (e ▸ a.isLt)
    simp [this]

/-- A sum over `Fin n` of `f a` times a value kept only at `a = k`. -/
theorem pick_mul (k : ℕ) (f : Fin n → ℝ) (c : ℝ) :
    ∑ a : Fin n, f a * (if k = a.val then c else 0) = xe f k * c := by
  rw [show (∑ a : Fin n, f a * (if k = a.val then c else 0)) =
    ∑ a : Fin n, (if k = a.val then f a * c else 0) from
    Finset.sum_congr rfl fun a _ => by split_ifs <;> simp, sum_pick]
  simp only [xe]; split_ifs <;> simp

/-- The form of one entry's share: `v xᵢ yⱼ`, plus `v xⱼ yᵢ` if `i ≠ j`. -/
theorem bil_part (e : Entry) (x y : Fin n → ℝ) :
    ∑ a : Fin n, x a * ∑ b : Fin n, part e a b * y b =
      (e.2.2 : ℝ) * xe x e.1 * xe y e.2.1 +
        (if e.1 ≠ e.2.1 then (e.2.2 : ℝ) * xe x e.2.1 * xe y e.1 else 0) := by
  have inner : ∀ a : Fin n, ∑ b : Fin n, part e a b * y b =
      (if e.1 = a.val then (e.2.2 : ℝ) * xe y e.2.1 else 0) +
        (if e.2.1 = a.val then (if e.1 ≠ e.2.1 then (e.2.2 : ℝ) * xe y e.1 else 0) else 0) := by
    intro a
    have h1 : ∀ b : Fin n, (if e.1 = a.val ∧ e.2.1 = b.val then (e.2.2 : ℝ) else 0) * y b =
        y b * (if e.2.1 = b.val then (if e.1 = a.val then (e.2.2 : ℝ) else 0) else 0) := by
      intro b; by_cases p : e.1 = a.val <;> by_cases q : e.2.1 = b.val <;> simp [p, q, mul_comm]
    have h2 : ∀ b : Fin n, (if e.1 ≠ e.2.1 ∧ e.2.1 = a.val ∧ e.1 = b.val then (e.2.2 : ℝ) else 0)
        * y b = y b * (if e.1 = b.val then
          (if e.1 ≠ e.2.1 ∧ e.2.1 = a.val then (e.2.2 : ℝ) else 0) else 0) := by
      intro b; by_cases p : e.1 ≠ e.2.1 <;> by_cases q : e.2.1 = a.val <;>
        by_cases r : e.1 = b.val <;> simp [p, q, r, mul_comm]
    simp only [part, add_mul, Finset.sum_add_distrib, h1, h2, pick_mul]
    by_cases p : e.1 = a.val <;> by_cases q : e.2.1 = a.val <;> by_cases r : e.1 = e.2.1 <;>
      simp [p, q, r, mul_comm]
  simp only [inner, mul_add, Finset.sum_add_distrib, pick_mul]
  by_cases r : e.1 = e.2.1 <;> simp [r] <;> ring

/-- The form of the stiffness of the entries, entry by entry. -/
theorem bil_stiff (E : List Entry) (x y : Fin n → ℝ) :
    bil (stiff E) x y = (E.map fun e => (e.2.2 : ℝ) * xe x e.1 * xe y e.2.1 +
      (if e.1 ≠ e.2.1 then (e.2.2 : ℝ) * xe x e.2.1 * xe y e.1 else 0)).sum := by
  have : bil (stiff E) x y = (E.map fun e => ∑ a : Fin n, x a * ∑ b : Fin n, part e a b * y b).sum
      := by
    simp only [bil, dotProduct, Matrix.mulVec, stiff]
    induction E with
    | nil => simp
    | cons e t ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]
      simp only [add_mul, Finset.sum_add_distrib, mul_add]
  rw [this]
  exact congrArg List.sum (List.map_congr_left fun e _ => bil_part e x y)

/-- The share of one entry in the sum of absolute values of row `k`. -/
noncomputable def absPart (e : Entry) (k : ℕ) : ℝ :=
  (if e.1 = k then |(e.2.2 : ℝ)| else 0) +
    (if e.2.1 = k then (if e.1 ≠ e.2.1 then |(e.2.2 : ℝ)| else 0) else 0)

/-- A sum over `Fin n` of a value kept only at `a = k`, times `f a`. -/
theorem pick_mul' (k : ℕ) (f : Fin n → ℝ) (c : ℝ) :
    ∑ a : Fin n, (if k = a.val then c else 0) * f a = c * xe f k := by
  rw [mul_comm c, ← pick_mul k f c]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The square of a coordinate. -/
theorem xe_sq (x : Fin n → ℝ) (k : ℕ) : xe (fun a => x a * x a) k = xe x k * xe x k := by
  simp only [xe]; split_ifs <;> simp

/-- **The row bound**: `xᵀ K x ≤ Σₖ rₖ xₖ²`, with `rₖ` the sum of the absolute values of row `k`
of the stiffness of the entries. -/
theorem quad_le_rowAbs (E : List Entry) (x : Fin n → ℝ) :
    bil (stiff E) x x ≤ ∑ a : Fin n, (E.map fun e => absPart e a.val).sum * (x a * x a) := by
  rw [bil_stiff]
  have rhs : ∑ a : Fin n, (E.map fun e => absPart e a.val).sum * (x a * x a) =
      (E.map fun e => |(e.2.2 : ℝ)| * (xe x e.1 * xe x e.1) +
        (if e.1 ≠ e.2.1 then |(e.2.2 : ℝ)| else 0) * (xe x e.2.1 * xe x e.2.1)).sum := by
    induction E with
    | nil => simp
    | cons e t ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] at ih ⊢
      rw [ih]
      simp only [absPart, add_mul, Finset.sum_add_distrib, pick_mul' _ (fun a => x a * x a),
        xe_sq]
  rw [rhs]
  refine List.sum_le_sum fun e _ => ?_
  set v : ℝ := (e.2.2 : ℝ)
  set p := xe x e.1
  set q := xe x e.2.1
  by_cases hij : e.1 = e.2.1
  · have hq : q = p := by simp only [p, q, hij]
    simp only [hij, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero, hq]
    nlinarith [le_abs_self v, mul_self_nonneg p]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
    rcases le_or_gt 0 v with hv | hv
    · rw [abs_of_nonneg hv]; nlinarith [sq_nonneg (p - q), mul_nonneg hv (sq_nonneg (p - q))]
    · rw [abs_of_neg hv]; nlinarith [sq_nonneg (p + q), mul_nonneg (neg_nonneg.mpr hv.le)
        (sq_nonneg (p + q))]

/-- The checker's absolute value is the absolute value. -/
theorem absR_eq (q : ℚ) : absR q = |q| := by
  unfold absR; split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (not_lt.mp h)).symm

/-- The share of an entry in row `k`, as the checker adds it. -/
def absPartQ (e : Entry) (k : ℕ) : ℚ :=
  (if e.1 = k then absR e.2.2 else 0) +
    (if e.2.1 = k then (if e.1 ≠ e.2.1 then absR e.2.2 else 0) else 0)

/-- The checker's share is the share. -/
theorem absPartQ_cast (e : Entry) (k : ℕ) : ((absPartQ e k : ℚ) : ℝ) = absPart e k := by
  simp only [absPartQ, absPart, absR_eq]
  split_ifs <;> simp

/-- An entry of a modified array. -/
theorem getD_modify (A : Array ℚ) (i k : ℕ) (f : ℚ → ℚ) (hk : k < A.size) :
    (A.modify i f).getD k 0 = if i = k then f (A.getD k 0) else A.getD k 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hk]
  split_ifs <;> simp

/-- After a list of entries, each row's total is its start value plus the shares. -/
theorem foldl_addAbs (L : List Entry) :
    ∀ (A : Array ℚ) (k : ℕ), k < A.size → (L.foldl addAbs A).size = A.size ∧
      (L.foldl addAbs A).getD k 0 = A.getD k 0 + (L.map fun e => absPartQ e k).sum := by
  induction L with
  | nil => intro A k _; simp
  | cons e t ih =>
    intro A k hk
    have hs : (addAbs A e).size = A.size := by
      simp only [addAbs]; split_ifs <;> simp
    have hv : (addAbs A e).getD k 0 = A.getD k 0 + absPartQ e k := by
      have hk' : k < (A.modify e.1 (· + absR e.2.2)).size := by simpa using hk
      unfold addAbs absPartQ
      by_cases h1 : e.1 = e.2.1
      · simp only [h1, ↓reduceIte, getD_modify _ _ _ _ hk, ne_eq, not_true_eq_false]
        split_ifs <;> ring
      · simp only [h1, ↓reduceIte, getD_modify _ _ _ _ hk', getD_modify _ _ _ _ hk, ne_eq,
          not_false_eq_true]
        split_ifs <;> ring
    obtain ⟨h1, h2⟩ := ih (addAbs A e) k (hs ▸ hk)
    refine ⟨by rw [List.foldl_cons, h1, hs], ?_⟩
    rw [List.foldl_cons, h2, hv, List.map_cons, List.sum_cons]
    ring

/-- The checker's sum of shares is the sum of shares. -/
theorem cast_sum_absPartQ (E : List Entry) (k : ℕ) :
    (((E.map fun e => absPartQ e k).sum : ℚ) : ℝ) = (E.map fun e => absPart e k).sum := by
  induction E with
  | nil => simp
  | cons e t ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, absPartQ_cast, ih]

/-- **The checker's one-pass row sums are the row sums of absolute values.** -/
theorem rowAbs_eq (E : List Entry) (k : ℕ) (hk : k < n) :
    (((rowAbs n E).getD k 0 : ℚ) : ℝ) = (E.map fun e => absPart e k).sum := by
  obtain ⟨_, h⟩ := foldl_addAbs E (Array.replicate n 0) k (by simpa using hk)
  rw [rowAbs, h]
  have h0 : (Array.replicate n (0 : ℚ)).getD k 0 = 0 := by
    simp [Array.getD_eq_getD_getElem?, hk]
  rw [h0, zero_add, cast_sum_absPartQ]

/-! ### What the checker's test gives -/

/-- The lumped masses of the checker, as real numbers. -/
noncomputable def massR (m : Array ℚ) : Fin m.size → ℝ := fun a => ((m.getD a.val 0 : ℚ) : ℝ)

/-- The parts of the checker's test. -/
theorem stepOk_parts {m : Array ℚ} {E : List Entry} {dt : ℚ} (h : stepOk m E dt = true) :
    ∀ i < m.size, 0 < m.getD i 0 ∧ dt * dt * (rowAbs m.size E).getD i 0 < 4 * m.getD i 0 := by
  simp only [stepOk, stepOkWith, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact fun i hi => h.2 i hi

/-- **A bound on the highest frequency**: if the checker accepts the step, there is `Λ` with
`Δt² Λ < 4` and `xᵀ K x ≤ Λ xᵀ M x` for every `x`. -/
theorem stepOk_bound {m : Array ℚ} {E : List Entry} {dt : ℚ} (h : stepOk m E dt = true) :
    ∃ Λ : ℝ, (dt : ℝ) ^ 2 * Λ < 4 ∧ ∀ x : Fin m.size → ℝ,
      bil (stiff E) x x ≤ Λ * bil (lumped (massR m)) x x := by
  have hp := stepOk_parts h
  set r : Fin m.size → ℝ := fun a => (E.map fun e => absPart e a.val).sum
  have hr : ∀ a : Fin m.size, r a = (((rowAbs m.size E).getD a.val 0 : ℚ) : ℝ) :=
    fun a => (rowAbs_eq E a.val a.isLt).symm
  have hm : ∀ a : Fin m.size, 0 < massR m a := fun a => by
    simp only [massR]; exact_mod_cast (hp a.val a.isLt).1
  have hlt : ∀ a : Fin m.size, (dt : ℝ) ^ 2 * (r a / massR m a) < 4 := by
    intro a
    have := (hp a.val a.isLt).2
    have h' : ((dt * dt * (rowAbs m.size E).getD a.val 0 : ℚ) : ℝ) <
        ((4 * m.getD a.val 0 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    rw [hr a, mul_div_assoc', div_lt_iff₀ (hm a)]
    simp only [massR]
    nlinarith
  by_cases hn : m.size = 0
  · refine ⟨0, by simp, fun x => ?_⟩
    have : ∀ y : Fin m.size → ℝ, y = 0 := fun y => funext fun a => absurd a.isLt (by omega)
    rw [this x]
    simp [bil]
  · have hne : (Finset.univ : Finset (Fin m.size)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    set Λ := Finset.univ.sup' hne fun a => r a / massR m a
    obtain ⟨a0, _, ha0⟩ := Finset.exists_mem_eq_sup' hne fun a => r a / massR m a
    refine ⟨Λ, by simp only [Λ, ha0]; exact hlt a0, fun x => ?_⟩
    refine (quad_le_rowAbs E x).trans ?_
    rw [bil_lumped, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hle : r a / massR m a ≤ Λ := Finset.le_sup' (fun a => r a / massR m a) (Finset.mem_univ a)
    have hra : r a ≤ Λ * massR m a := by rwa [div_le_iff₀ (hm a)] at hle
    have hx : 0 ≤ x a * x a := mul_self_nonneg _
    calc r a * (x a * x a) ≤ Λ * massR m a * (x a * x a) := mul_le_mul_of_nonneg_right hra hx
      _ = Λ * (x a * (massR m a * x a)) := by ring

/-- **The step is stable**: if the checker accepts it and the stiffness is positive
semidefinite, every solution of the scheme has steps bounded by its starting energy:
`(uₖ₊₁ − uₖ)ᵀ M (uₖ₊₁ − uₖ) ≤ C` for every `k`, the same `C`. -/
theorem stepOk_stable {m : Array ℚ} {E : List Entry} {dt : ℚ} (h : stepOk m E dt = true)
    (hpsd : ∀ x, 0 ≤ bil (stiff (n := m.size) E) x x) (u : ℕ → Fin m.size → ℝ)
    (hu : ∀ k, Step (lumped (massR m)) (stiff E) dt (u k) (u (k + 1)) (u (k + 2))) :
    ∃ C : ℝ, ∀ k, bil (lumped (massR m)) (u (k + 1) - u k) (u (k + 1) - u k) ≤ C := by
  obtain ⟨Λ, hΛ4, hΛ⟩ := stepOk_bound h
  have hpos : 0 < 1 - (dt : ℝ) ^ 2 * Λ / 4 := by linarith
  refine ⟨energy (lumped (massR m)) (stiff E) dt (u 1) (u 0) / (1 - (dt : ℝ) ^ 2 * Λ / 4),
    fun k => ?_⟩
  rw [le_div_iff₀ hpos, mul_comm]
  exact increment_bounded (lumped_symm _) (stiff_symm E) hpsd hΛ u hu k

/-- **Every mode is within the limit**: if the checker accepts the step, every natural mode
`K φ = λ M φ` (`φ ≠ 0`) has `Δt² λ < 4`, that is `Δt < 2 / ω` for `λ = ω² > 0`. -/
theorem stepOk_modes {m : Array ℚ} {E : List Entry} {dt : ℚ} (h : stepOk m E dt = true)
    {φ : Fin m.size → ℝ} (hφ : φ ≠ 0) {lam : ℝ}
    (hmode : stiff E *ᵥ φ = lam • (lumped (massR m) *ᵥ φ)) : (dt : ℝ) ^ 2 * lam < 4 := by
  obtain ⟨Λ, hΛ4, hΛ⟩ := stepOk_bound h
  have hp := stepOk_parts h
  have hpd : ∀ x : Fin m.size → ℝ, x ≠ 0 → 0 < bil (lumped (massR m)) x x := by
    intro x hx
    rw [bil_lumped]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
    have hma : 0 < massR m a := by simp only [massR]; exact_mod_cast (hp a.val a.isLt).1
    refine Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
    · have : 0 < massR m b := by simp only [massR]; exact_mod_cast (hp b.val b.isLt).1
      nlinarith [mul_self_nonneg (x b)]
    · have : 0 < x a * x a := mul_self_pos.mpr ha
      nlinarith
  have hle := eigen_le hpd hΛ hφ hmode
  nlinarith [sq_nonneg (dt : ℝ)]

end CentralDiff

end Englib
