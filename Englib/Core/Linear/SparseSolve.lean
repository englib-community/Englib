/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Linear.SparseCheck
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Error bounds for large sparse symmetric models

Finite element and network models give a linear system `K u = f` whose matrix `K` is large,
sparse and symmetric positive definite (a stiffness or conductance matrix). A solver returns an
approximate answer `v` in floating point. This file proves what the check of
`Englib.Core.Linear.SparseCheck` gives: how far `v` can be from the exact solution, with work that
grows with the size of a Cholesky factor, not with `n²`.

The certificate gives sparse columns `ℓ₁, …, ℓₘ` (in practice a rounded Cholesky factor of
`K − μ I`). The check forms the leftover `E = K − μ I − Σₖ ℓₖ ℓₖᵀ` (scaled to whole numbers),
and checks that each diagonal entry of `E` is at least half the sum of the sizes of the entries
off the diagonal in its row and column. Then `xᵀ E x ≥ 0` for every `x`, so
`xᵀ K x ≥ μ |x|²`: `K` is at least `μ` stiff in every direction. With the residual
`r = f − K v`, every entry of the error obeys `(uᵢ − vᵢ)² ≤ |r|² / μ²`.

## Main definitions

* `SparseSolve.ksum`, `SparseSolve.quad`, `SparseSolve.sqn`, `SparseSolve.Solves`.

## Main statements

* `SparseSolve.psdOk_sound`: the form is never negative.
* `SparseSolve.quad_ge`: `m |x|² ≤ cK xᵀ K x`.
* `SparseSolve.error_sq_le`: **`μ² (uᵢ − vᵢ)² ≤ |r|²` for every solution `u`**.
* `SparseSolve.exists_solution`: the exact solution exists.
* `SparseSolve.solveOk_sound`: what the whole check proves.

## Implementation notes

The positivity test is diagonal dominance of the leftover, read on the form itself: each entry
`a xᵢ xⱼ` off the diagonal is at least `−|a| (xᵢ² + xⱼ²) / 2`. No symmetry is needed. Rounding
in the factor only has to stay below `μ` for the test to pass. This is the classical way of
verified numerics to prove a lower bound on the smallest eigenvalue (Rump's `isspd`), done here
in exact arithmetic.

## Tags

sparse matrix, finite elements, Cholesky, positive definite, error bound, verified numerics
-/

@[expose] public section

open Matrix

namespace Englib

namespace SparseSolve

/-! ### Sums over lists -/

section Sums

variable {β : Type} (l : List β)

theorem lsum_neg (f : β → ℚ) : (l.map fun a => -f a).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem lsum_add (f g : β → ℚ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem lsum_mul (c : ℚ) (f : β → ℚ) : (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem lsum_le {f g : β → ℚ} (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem lsum_nonneg {f : β → ℚ} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum := by
  simpa using lsum_le l (f := fun _ => 0) h

theorem le_lsum {f : β → ℚ} (h : ∀ a ∈ l, 0 ≤ f a) {a : β} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · linarith [lsum_nonneg l fun c hc => h c (List.mem_cons_of_mem _ hc)]
    · linarith [h b List.mem_cons_self, ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) ha]

end Sums

/-! ### Sums of keyed whole numbers -/

/-- The sum of `c · g k` over a list of pairs `(k, c)` with whole `c`. -/
def ksum {α : Type} (g : α → ℚ) (l : List (α × ℤ)) : ℚ := (l.map fun t => (t.2 : ℚ) * g t.1).sum

variable {α : Type}

@[simp] theorem ksum_nil (g : α → ℚ) : ksum g [] = 0 := rfl

@[simp] theorem ksum_cons (g : α → ℚ) (t : α × ℤ) (l : List (α × ℤ)) :
    ksum g (t :: l) = (t.2 : ℚ) * g t.1 + ksum g l := by simp [ksum]

@[simp] theorem ksum_append (g : α → ℚ) (l m : List (α × ℤ)) :
    ksum g (l ++ m) = ksum g l + ksum g m := by simp [ksum]

theorem ksum_flatMap {β : Type} (g : α → ℚ) (l : List β) (h : β → List (α × ℤ)) :
    ksum g (l.flatMap h) = (l.map fun b => ksum g (h b)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, ih]

theorem ksum_perm (g : α → ℚ) {l m : List (α × ℤ)} (h : l.Perm m) : ksum g l = ksum g m :=
  (h.map _).sum_eq

theorem ksum_mergeStep [DecidableEq α] (g : α → ℚ) (acc : List (α × ℤ)) (t : α × ℤ) :
    ksum g (mergeStep acc t) = ksum g acc + (t.2 : ℚ) * g t.1 := by
  unfold mergeStep
  split
  · split
    · rename_i h; simp [h]; ring
    · simp; ring
  · simp

theorem ksum_foldl_mergeStep [DecidableEq α] (g : α → ℚ) (l acc : List (α × ℤ)) :
    ksum g (l.foldl mergeStep acc) = ksum g acc + ksum g l := by
  induction l generalizing acc with
  | nil => simp
  | cons t l ih => simp [List.foldl_cons, ih, ksum_mergeStep]; ring

@[simp] theorem ksum_mergeRuns [DecidableEq α] (g : α → ℚ) (l : List (α × ℤ)) :
    ksum g (mergeRuns l) = ksum g l := by
  simp [mergeRuns, ksum_foldl_mergeStep]

/-! ### Positive forms -/

/-- The value of `xᵢ xⱼ` at the position `(i, j)`. -/
def pairVal (x : ℕ → ℚ) (k : ℕ × ℕ) : ℚ := x k.1 * x k.2

/-- The value of `xₖ²` at the index `k`. -/
def sqVal (x : ℕ → ℚ) (k : ℕ) : ℚ := x k * x k

theorem ksum_canon (x : ℕ → ℚ) (T : List Entry) :
    ksum (pairVal x) (T.map canon) = ksum (pairVal x) T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [List.map_cons, ksum_cons, ih, canon, pairVal]
    congr 1
    rcases le_total t.1.1 t.1.2 with h | h
    · simp [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; ring

theorem lower_le (x : ℕ → ℚ) (t : Entry) :
    ksum (sqVal x) (lower t) ≤ 2 * ((t.2 : ℚ) * pairVal x t.1) := by
  unfold lower
  split
  · rename_i h; simp [sqVal, pairVal, h]; ring_nf; rfl
  · have habs : (((t.2.natAbs : ℤ)) : ℚ) = |(t.2 : ℚ)| := by
      rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
    simp only [ksum_cons, ksum_nil, sqVal, pairVal, Int.cast_neg, habs]
    rcases le_total 0 (t.2 : ℚ) with ha | ha
    · rw [abs_of_nonneg ha]; nlinarith [mul_nonneg ha (sq_nonneg (x t.1.1 + x t.1.2))]
    · rw [abs_of_nonpos ha]
      nlinarith [mul_nonneg (neg_nonneg.2 ha) (sq_nonneg (x t.1.1 - x t.1.2))]

theorem ksum_lower_le (x : ℕ → ℚ) (N : List Entry) :
    ksum (sqVal x) (N.flatMap lower) ≤ 2 * ksum (pairVal x) N := by
  induction N with
  | nil => simp
  | cons t N ih =>
    rw [List.flatMap_cons, ksum_append, ksum_cons, mul_add]
    exact add_le_add (lower_le x t) ih

/-- **Soundness of the positivity check**: the form is never negative. -/
theorem psdOk_sound {T : List Entry} (h : psdOk T = true) (x : ℕ → ℚ) :
    0 ≤ ksum (pairVal x) T := by
  unfold psdOk at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  rw [← ksum_canon, ksum_perm _ (List.mergeSort_perm _ entryLe).symm, ← ksum_mergeRuns]
  have h2 := ksum_lower_le x (mergeRuns ((T.map canon).mergeSort entryLe))
  rw [ksum_perm _ (List.mergeSort_perm _ (fun a b : ℕ × ℤ => decide (a.1 ≤ b.1))).symm,
    ← ksum_mergeRuns (α := ℕ)] at h2
  have h3 : 0 ≤ ksum (sqVal x) (mergeRuns ((List.flatMap lower (mergeRuns
      ((T.map canon).mergeSort entryLe))).mergeSort fun a b => decide (a.1 ≤ b.1))) :=
    lsum_nonneg _ fun t ht => mul_nonneg (by exact_mod_cast h t ht) (mul_self_nonneg _)
  linarith

/-! ### The matrix and the leftover -/

/-- The quadratic form `Σᵢ xᵢ (K_num x)ᵢ` of the whole-number rows. -/
def quad (K : Array Row) (x : ℕ → ℚ) : ℚ :=
  ((List.range K.size).map fun i => x i * dotQ x (K.getD i [])).sum

/-- The squared length `Σᵢ xᵢ²` over the first `n` entries. -/
def sqn (n : ℕ) (x : ℕ → ℚ) : ℚ := ((List.range n).map fun i => x i * x i).sum

@[simp] theorem dotQ_nil (x : ℕ → ℚ) : dotQ x [] = 0 := rfl

@[simp] theorem dotQ_cons (x : ℕ → ℚ) (p : ℕ × ℤ) (l : Row) :
    dotQ x (p :: l) = (p.2 : ℚ) * x p.1 + dotQ x l := by simp [dotQ]

theorem ksum_rowTerms (i : ℕ) (c : ℤ) (row : Row) (x : ℕ → ℚ) :
    ksum (pairVal x) (row.map fun p => ((i, p.1), c * p.2)) = c * (x i * dotQ x row) := by
  induction row with
  | nil => simp
  | cons p row ih =>
    rw [List.map_cons, ksum_cons, ih, dotQ_cons]; simp only [pairVal]; push_cast; ring

theorem ksum_kTerms (K : Array Row) (c : ℤ) (x : ℕ → ℚ) :
    ksum (pairVal x) (kTerms K c) = c * quad K x := by
  unfold kTerms quad
  rw [ksum_flatMap, ← lsum_mul]
  exact congrArg List.sum (List.map_congr_left fun i _ => ksum_rowTerms i c _ x)

theorem ksum_diag (l : List ℕ) (m : ℤ) (x : ℕ → ℚ) :
    ksum (pairVal x) (l.map fun i => ((i, i), -m)) = -(m * (l.map fun i => x i * x i).sum) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, pairVal]; ring

theorem ksum_outerHalf (c : ℤ) (l : Row) (x : ℕ → ℚ) :
    ksum (pairVal x) (outerHalf c l) = -(c * (dotQ x l * dotQ x l)) := by
  induction l with
  | nil => simp [outerHalf, dotQ]
  | cons p l ih =>
    have hrow : ksum (pairVal x) (l.map fun q => ((p.1, q.1), -(2 * c * (p.2 * q.2)))) =
        -(2 * c * p.2 * x p.1 * dotQ x l) := by
      clear ih
      induction l with
      | nil => simp
      | cons q l ih2 =>
        rw [List.map_cons, ksum_cons, ih2, dotQ_cons]; simp only [pairVal]; push_cast; ring
    simp only [outerHalf, ksum_cons, ksum_append, hrow, ih, pairVal]
    simp [dotQ]; ring

/-- **The form of `K_num` is at least `m / cK` times `|x|²`**, when the leftover passes the
check and `cL ≥ 0`. -/
theorem quad_ge {K : Array Row} {cK m cL : ℤ} {L : List Row} (hL : 0 ≤ cL)
    (h : psdOk (eTerms K cK m cL L) = true) (x : ℕ → ℚ) :
    (m : ℚ) * sqn K.size x ≤ cK * quad K x := by
  have h0 := psdOk_sound h x
  unfold eTerms at h0
  rw [ksum_append, ksum_append, ksum_kTerms, ksum_diag, ksum_flatMap] at h0
  have hs : 0 ≤ (L.map fun l => -ksum (pairVal x) (outerHalf cL l)).sum :=
    lsum_nonneg L fun l _ => by
      rw [ksum_outerHalf, neg_neg]
      exact mul_nonneg (by exact_mod_cast hL) (mul_self_nonneg _)
  rw [lsum_neg] at hs
  unfold sqn
  linarith

/-! ### The error of an answer -/

/-- `u` solves the model `(K_num / dK) u = f`: every row gives its right-hand side. -/
def Solves (K : Array Row) (dK : ℕ) (f u : ℕ → ℚ) : Prop :=
  ∀ i < K.size, dotQ u (K.getD i []) / dK = f i

/-- `dotQ` is linear in the vector. -/
theorem dotQ_sub (l : Row) (x y : ℕ → ℚ) :
    dotQ (fun j => x j - y j) l = dotQ x l - dotQ y l := by
  induction l with
  | nil => simp
  | cons p l ih => rw [dotQ_cons, dotQ_cons, dotQ_cons, ih]; ring

/-- **Every entry of the error is bounded by the residual**: if the form of the model is at
least `μ |x|²` for every `x` (`μ > 0`), then any solution `u` has `μ² (uᵢ − vᵢ)² ≤ |r|²`. -/
theorem error_sq_le {K : Array Row} {dK : ℕ} (hdK : 0 < dK) {μ : ℚ} (hμ : 0 < μ)
    (hK : ∀ x, μ * sqn K.size x ≤ quad K x / dK) {f u v : ℕ → ℚ} (hu : Solves K dK f u)
    {i : ℕ} (hi : i < K.size) :
    μ * μ * ((u i - v i) * (u i - v i)) ≤ sqn K.size (resid K dK f v) := by
  set e : ℕ → ℚ := fun j => u j - v j with he
  set n := K.size
  have hd : (0 : ℚ) < dK := by exact_mod_cast hdK
  have hq : quad K e / dK = ((List.range n).map fun j => e j * resid K dK f v j).sum := by
    unfold quad
    rw [div_eq_mul_inv, mul_comm, ← lsum_mul]
    congr 1
    apply List.map_congr_left
    intro j hj
    have := hu j (List.mem_range.1 hj)
    rw [he, dotQ_sub, resid]
    rw [div_eq_iff hd.ne'] at this
    rw [this]
    field_simp
  -- `eⱼ rⱼ ≤ μ eⱼ² / 2 + rⱼ² / (2 μ)`
  have hamgm : ((List.range n).map fun j => e j * resid K dK f v j).sum ≤
      μ / 2 * sqn n e + 1 / (2 * μ) * sqn n (resid K dK f v) := by
    unfold sqn
    rw [← lsum_mul, ← lsum_mul, ← lsum_add]
    apply lsum_le
    intro j _
    have h0 : μ / 2 * (e j * e j) + 1 / (2 * μ) * (resid K dK f v j * resid K dK f v j) -
        e j * resid K dK f v j = (μ * e j - resid K dK f v j) ^ 2 / (2 * μ) := by
      field_simp; ring
    have : 0 ≤ (μ * e j - resid K dK f v j) ^ 2 / (2 * μ) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  have h1 := hK e
  -- so `μ² |e|² ≤ |r|²`
  have h2 : μ * μ * sqn n e ≤ sqn n (resid K dK f v) := by
    have h3 : μ / 2 * sqn n e ≤ 1 / (2 * μ) * sqn n (resid K dK f v) := by linarith
    have h4 : μ * μ * sqn n e = 2 * μ * (μ / 2 * sqn n e) := by ring
    have h5 : sqn n (resid K dK f v) = 2 * μ * (1 / (2 * μ) * sqn n (resid K dK f v)) := by
      field_simp
    rw [h4, h5]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  -- one entry is at most the whole length
  have hone : e i * e i ≤ sqn n e := by
    unfold sqn
    exact le_lsum (List.range n) (f := fun j => e j * e j) (fun _ _ => mul_self_nonneg _)
      (List.mem_range.2 hi)
  calc μ * μ * (e i * e i) ≤ μ * μ * sqn n e :=
        mul_le_mul_of_nonneg_left hone (by positivity)
    _ ≤ _ := h2

/-! ### The exact solution exists -/

/-- The matrix of the whole-number rows (entries in the same place added up). -/
def toMatrix (K : Array Row) : Matrix (Fin K.size) (Fin K.size) ℚ :=
  Matrix.of fun i j => ((((K.getD i []).filter fun p => p.1 = j.val).map Prod.snd).sum : ℤ)

/-- A vector on `Fin n`, extended by 0. -/
def ext {n : ℕ} (y : Fin n → ℚ) (j : ℕ) : ℚ := if h : j < n then y ⟨j, h⟩ else 0

theorem dotQ_ext {n : ℕ} (l : Row) (hl : ∀ p ∈ l, p.1 < n) (y : Fin n → ℚ) :
    dotQ (ext y) l =
      ∑ j : Fin n, ((((l.filter fun p => p.1 = j.val).map Prod.snd).sum : ℤ) : ℚ) * y j := by
  induction l with
  | nil => simp [dotQ]
  | cons p l ih =>
    have ih' := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hp : p.1 < n := hl p List.mem_cons_self
    have hsplit : dotQ (ext y) (p :: l) = (p.2 : ℚ) * ext y p.1 + dotQ (ext y) l := by
      simp [dotQ]
    rw [hsplit, ih']
    have : ∀ j : Fin n, ((((p :: l).filter fun q => q.1 = j.val).map Prod.snd).sum : ℚ) =
        (if p.1 = j.val then (p.2 : ℚ) else 0) +
          ((((l.filter fun q => q.1 = j.val).map Prod.snd).sum : ℤ) : ℚ) := by
      intro j
      by_cases h : p.1 = j.val <;> simp [h]
    simp only [this, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    congr 1
    rw [Finset.sum_eq_single (⟨p.1, hp⟩ : Fin n)]
    · simp [ext, hp]
    · intro j _ hj
      have h : p.1 ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [h]
    · simp

/-- The matrix times a vector is the rows times the vector, when every column is in range. -/
theorem mulVec_toMatrix {K : Array Row} (hcol : ∀ i < K.size, ∀ p ∈ K.getD i [], p.1 < K.size)
    (y : Fin K.size → ℚ) (i : Fin K.size) :
    (toMatrix K *ᵥ y) i = dotQ (ext y) (K.getD i []) := by
  rw [dotQ_ext _ (hcol i i.2)]
  simp [toMatrix, Matrix.mulVec, dotProduct]

/-- **The exact solution exists**, when the form of the model is at least `μ |x|²` with
`μ > 0` and every column is in range. -/
theorem exists_solution {K : Array Row} {dK : ℕ} (hdK : 0 < dK) {μ : ℚ} (hμ : 0 < μ)
    (hK : ∀ x, μ * sqn K.size x ≤ quad K x / dK)
    (hcol : ∀ i < K.size, ∀ p ∈ K.getD i [], p.1 < K.size) (f : ℕ → ℚ) :
    ∃ u, Solves K dK f u := by
  set n := K.size
  have hinj : Function.Injective (toMatrix K).mulVec := by
    intro y z hyz
    have h0 : toMatrix K *ᵥ (y - z) = 0 := by rw [Matrix.mulVec_sub, hyz, sub_self]
    have hq : quad K (ext (y - z)) = 0 := by
      unfold quad
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
      have hj' := List.mem_range.1 hj
      rw [← mulVec_toMatrix hcol _ ⟨j, hj'⟩, h0]
      simp
    have hs := hK (ext (y - z))
    rw [hq, zero_div] at hs
    have hsq : sqn n (ext (y - z)) = 0 := by
      have hnn : 0 ≤ sqn n (ext (y - z)) := lsum_nonneg _ fun _ _ => mul_self_nonneg _
      nlinarith
    funext j
    have hone : ext (y - z) j * ext (y - z) j ≤ sqn n (ext (y - z)) := by
      unfold sqn
      exact le_lsum (List.range n) (f := fun k => ext (y - z) k * ext (y - z) k)
        (fun _ _ => mul_self_nonneg _) (List.mem_range.2 j.2)
    rw [hsq] at hone
    have : ext (y - z) j = 0 := by nlinarith [mul_self_nonneg (ext (y - z) j)]
    have h2 : y j - z j = 0 := by simpa [ext, j.2] using this
    linarith
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  obtain ⟨y, hy⟩ := hsurj fun i => dK * f i.val
  refine ⟨ext y, fun i hi => ?_⟩
  rw [← mulVec_toMatrix hcol y ⟨i, hi⟩, hy]
  have hd : (dK : ℚ) ≠ 0 := by exact_mod_cast hdK.ne'
  field_simp

/-! ### The whole check -/

theorem absQ_eq (q : ℚ) : absQ q = |q| := by
  unfold absQ
  split
  · rename_i h; rw [abs_of_neg h]
  · rename_i h; rw [abs_of_nonneg (not_lt.1 h)]

theorem foldl_add_eq (l : List ℚ) (a : ℚ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [ih]; ring

/-- **Soundness**: if the check passes, then with `μ = m / (cK dK)` the model
`(K_num / dK) u = f` has a solution, and every solution `u` has, for every entry,
`μ² (uᵢ − vᵢ)² ≤ |r|²` and `|uᵢ| ≤ limᵢ`. -/
theorem solveOk_sound {K : Array Row} {dK : ℕ} {cK m cL : ℤ} {L : List Row}
    {f v lim : ℕ → ℚ} (h : solveOk K dK cK m cL L f v lim = true) :
    (∃ u, Solves K dK f u) ∧ ∀ u, Solves K dK f u → ∀ i < K.size,
      stiffness dK cK m * stiffness dK cK m * ((u i - v i) * (u i - v i)) ≤
        sqn K.size (resid K dK f v) ∧ |u i| ≤ lim i := by
  unfold solveOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hdK, hcK⟩, hm⟩, hcL⟩, hcol⟩, hpsd⟩, hlim⟩ := h
  set μ := stiffness dK cK m with hμdef
  have hd : (0 : ℚ) < dK := by exact_mod_cast hdK
  have hc : (0 : ℚ) < cK := by exact_mod_cast hcK
  have hμ : 0 < μ := by
    rw [hμdef, stiffness]; exact div_pos (by exact_mod_cast hm) (mul_pos hc hd)
  have hK : ∀ x, μ * sqn K.size x ≤ quad K x / dK := by
    intro x
    have := quad_ge hcL hpsd x
    rw [hμdef, stiffness, le_div_iff₀ hd]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hc hd)]
    nlinarith
  refine ⟨exists_solution hdK hμ hK (fun i hi p hp => hcol i hi p hp) f, fun u hu i hi => ?_⟩
  have he := error_sq_le (v := v) hdK hμ hK hu hi
  refine ⟨he, ?_⟩
  obtain ⟨hv, hr⟩ := hlim i hi
  rw [resid2, foldl_add_eq, zero_add] at hr
  rw [absQ_eq] at hv hr
  have hsq : (u i - v i) * (u i - v i) ≤ (lim i - |v i|) * (lim i - |v i|) := by
    have hμ2 : 0 < μ * μ := mul_pos hμ hμ
    have : μ * μ * ((u i - v i) * (u i - v i)) ≤
        μ * μ * ((lim i - |v i|) * (lim i - |v i|)) := le_trans he (by unfold sqn; exact hr)
    exact le_of_mul_le_mul_left this hμ2
  have hab : |u i - v i| ≤ lim i - |v i| :=
    abs_le_of_sq_le_sq (by rw [sq, sq]; exact hsq) (by linarith)
  calc |u i| = |(u i - v i) + v i| := by rw [sub_add_cancel]
    _ ≤ |u i - v i| + |v i| := abs_add_le _ _
    _ ≤ lim i := by linarith

end SparseSolve

end Englib
