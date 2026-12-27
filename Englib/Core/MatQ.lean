/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs
public import Init
public import Englib.Core.QuadForm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Block

/-!
# Matrices over `Rat` without Mathlib: they are Mathlib's

Each operation of `Englib.Core.MatQ.Defs`, which the checker runs, is the same as Mathlib's on
`Matrix ι κ ℚ`, so what a checker computes is what a model stated with Mathlib means. It holds
for index types whose list of elements has each element once (`MatQ.LawfulEnum`): `Fin n`,
`Unit`, and the sums `α ⊕ β` and products `α × β` of such types.

## Main statements

* `MatQ.sum_eq`: the sum over the list is Mathlib's sum over all elements.
* `MatQ.mul_eq`, `MatQ.mulVec_eq`, `MatQ.transpose_eq`, `MatQ.diagonal_eq`, `MatQ.one_eq`,
  `MatQ.add_eq`, `MatQ.sub_eq`, `MatQ.neg_eq`, `MatQ.fromBlocks_eq`, `MatQ.smul_eq`,
  `MatQ.quad_eq`, `MatQ.ldl_eq`: the operations are Mathlib's.
* `MatQ.memo_eq`: a stored matrix is the matrix.
* `MatQ.same_iff`, `MatQ.nonneg_iff`: the checks over the list are over every element.
* `MatQ.psdCert_iff`: the light `LDLᵀ` certificate is `Englib.PSDCert`.

## Summary

- Contents: matrices over `Rat` that the checker runs without Mathlib (products, transposes,
  blocks, `LDLᵀ` certificates), indexed by `Fin n` and sums and products of index types
- Results: every operation is Mathlib's on `Matrix`
-/

@[expose] public section

namespace Englib

namespace MatQ

open Matrix

instance : LawfulEnum Unit :=
  ⟨List.nodup_singleton _, fun _ => List.mem_singleton_self _, fun _ => rfl⟩

instance {α β : Type} [Enum α] [Enum β] [LawfulEnum α] [LawfulEnum β] :
    LawfulEnum (α ⊕ β) where
  nodup := by
    simp only [Enum.elems]
    refine List.nodup_append.2 ⟨(LawfulEnum.nodup (ι := α)).map Sum.inl_injective,
      (LawfulEnum.nodup (ι := β)).map Sum.inr_injective, ?_⟩
    simp
  complete := by
    rintro (a | b) <;> simp [Enum.elems, LawfulEnum.complete]
  pos_spec := by
    rintro (a | b)
    · have h := LawfulEnum.pos_spec a
      have hl : Enum.pos a < (Enum.elems : List α).length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
      simp only [Enum.elems, Enum.pos, Sum.elim_inl]
      rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, h]; rfl
    · have h := LawfulEnum.pos_spec b
      simp only [Enum.elems, Enum.pos, Sum.elim_inr]
      rw [List.getElem?_append_right (by simp), List.getElem?_map]
      simp [h]

/-- In `l₁.flatMap fun a => l₂.map (a, ·)`, the pair `(l₁[p], l₂[q])` is at `p · |l₂| + q`. -/
private lemma getElem?_flatMap_pairs {α β : Type} (l₁ : List α) (l₂ : List β) {p q : ℕ} {a : α}
    {b : β} (ha : l₁[p]? = some a) (hb : l₂[q]? = some b) :
    (l₁.flatMap fun a => l₂.map (a, ·))[p * l₂.length + q]? = some (a, b) := by
  have hq : q < l₂.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hb; exact absurd hb (by simp)
  induction l₁ generalizing p with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by simpa using hq),
        List.getElem?_map, hb]; rfl
    | succ p =>
      simp only [List.getElem?_cons_succ] at ha
      rw [List.getElem?_append_right (by simp; nlinarith), List.length_map]
      rw [show (p + 1) * l₂.length + q - l₂.length = p * l₂.length + q by
        rw [Nat.succ_mul]; omega]
      exact ih ha

instance {α β : Type} [Enum α] [Enum β] [LawfulEnum α] [LawfulEnum β] :
    LawfulEnum (α × β) where
  nodup := by
    simp only [Enum.elems]
    exact (LawfulEnum.nodup (ι := α)).product (LawfulEnum.nodup (ι := β))
  complete := by
    rintro ⟨a, b⟩
    simp [Enum.elems, LawfulEnum.complete]
  pos_spec := by
    rintro ⟨a, b⟩
    exact getElem?_flatMap_pairs _ _ (LawfulEnum.pos_spec a) (LawfulEnum.pos_spec b)

variable {ι κ μ : Type}

/-- A function `ι → κ → ℚ` seen as Mathlib's `Matrix ι κ ℚ`: the same function. The statements
below take functions, as the checker's matrices are, and use `asMat` for Mathlib's operations. -/
abbrev asMat (A : ι → κ → ℚ) : Matrix ι κ ℚ := A

/-- A Mathlib matrix seen as a function: the same function. The statements below give their
results as functions, so that rewriting with them keeps the checker's types. -/
abbrev ofMat (A : Matrix ι κ ℚ) : ι → κ → ℚ := A

/-- **The sum over the list is the sum over every element.** -/
theorem sum_eq [Enum ι] [LawfulEnum ι] [Fintype ι] (f : ι → ℚ) : sum f = ∑ i, f i := by
  classical
  rw [sum, ← List.sum_toFinset f LawfulEnum.nodup]
  congr 1
  ext i
  simp [LawfulEnum.complete i]

/-- **The dot product is Mathlib's `dotProduct`.** -/
theorem dot_eq [Enum ι] [LawfulEnum ι] [Fintype ι] (x y : ι → ℚ) : dot x y = x ⬝ᵥ y := by
  simp only [dot, sum_eq, dotProduct]

/-- **The product is Mathlib's.** -/
theorem mul_eq [Enum κ] [LawfulEnum κ] [Fintype κ] (A : ι → κ → ℚ)
    (B : κ → μ → ℚ) : mul A B = ofMat (asMat A * asMat B) := by
  funext i j
  simp only [mul, dot_eq, Matrix.mul_apply, dotProduct]

/-- **The matrix-vector product is Mathlib's.** -/
theorem mulVec_eq [Enum κ] [LawfulEnum κ] [Fintype κ] (A : ι → κ → ℚ)
    (x : κ → ℚ) : mulVec A x = asMat A *ᵥ x := by
  funext i
  simp only [mulVec, dot_eq, Matrix.mulVec]

/-- **The transpose is Mathlib's.** -/
theorem transpose_eq (A : ι → κ → ℚ) : transpose A = ofMat (asMat A)ᵀ := rfl

/-- **The diagonal matrix is Mathlib's.** -/
theorem diagonal_eq [DecidableEq ι] (d : ι → ℚ) : diagonal d = ofMat (Matrix.diagonal d) := by
  funext i j
  simp only [diagonal, Matrix.diagonal_apply]

/-- **The identity is Mathlib's.** -/
theorem one_eq [DecidableEq ι] : one = ofMat (1 : Matrix ι ι ℚ) := by
  rw [one, diagonal_eq]
  exact Matrix.diagonal_one

/-- **The sum is Mathlib's.** -/
theorem add_eq (A B : ι → κ → ℚ) : add A B = ofMat (asMat A + asMat B) := rfl

/-- **The difference is Mathlib's.** -/
theorem sub_eq (A B : ι → κ → ℚ) : sub A B = ofMat (asMat A - asMat B) := rfl

/-- **The negation is Mathlib's.** -/
theorem neg_eq (A : ι → κ → ℚ) : neg A = ofMat (-asMat A) := rfl

/-- **The block matrix is Mathlib's.** -/
theorem fromBlocks_eq {ν : Type} (A : ι → κ → ℚ) (B : ι → μ → ℚ) (C : ν → κ → ℚ)
    (D : ν → μ → ℚ) :
    fromBlocks A B C D = ofMat (Matrix.fromBlocks (asMat A) (asMat B) (asMat C) (asMat D)) := by
  funext i j
  cases i <;> cases j <;> rfl

/-- **The scalar multiple is Mathlib's.** -/
theorem smul_eq (c : ℚ) (A : ι → κ → ℚ) : smul c A = ofMat (c • asMat A) := rfl

/-- **The quadratic form is `Englib.quadForm`.** -/
theorem quad_eq [Enum ι] [LawfulEnum ι] [Fintype ι] (P : ι → ι → ℚ)
    (x : ι → ℚ) : quad P x = quadForm (asMat P) x := by
  simp only [quad, quadForm, dot_eq, mulVec_eq]

/-- **A stored matrix is the matrix.** -/
theorem memo_eq [Enum ι] [Enum κ] [LawfulEnum ι] [LawfulEnum κ] (A : ι → κ → ℚ) :
    memo A = A := by
  funext i j
  have hi := LawfulEnum.pos_spec i
  have hj := LawfulEnum.pos_spec j
  simp only [memo, ofEntries, entries, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    Array.getElem?_map, hi, hj, Option.map_some, Option.getD_some, List.toArray]

/-- **`Same` is equality.** -/
theorem same_iff [Enum ι] [Enum κ] [LawfulEnum ι] [LawfulEnum κ]
    {A B : ι → κ → ℚ} : Same A B ↔ A = B :=
  ⟨fun h => funext fun i => funext fun j =>
    h i (LawfulEnum.complete i) j (LawfulEnum.complete j),
   fun h _ _ _ _ => by rw [h]⟩

/-- **Counting over the list is counting over the type**: the elements where `p` holds. -/
theorem card_filter_eq_countP [Enum ι] [LawfulEnum ι] [Fintype ι]
    (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Enum.elems : List ι).countP fun i => decide (p i) := by
  classical
  have h : Finset.univ.filter p =
      ((Enum.elems : List ι).filter fun i => decide (p i)).toFinset := by
    ext i
    simp [LawfulEnum.complete i]
  rw [h, List.toFinset_card_of_nodup (LawfulEnum.nodup.filter _), List.countP_eq_length_filter]

/-- **`Nonneg` is about every entry.** -/
theorem nonneg_iff [Enum ι] [LawfulEnum ι] {d : ι → ℚ} : Nonneg d ↔ ∀ i, 0 ≤ d i :=
  ⟨fun h i => h i (LawfulEnum.complete i), fun h i _ => h i⟩

/-- `L · diag(D) · Lᵀ`, entry by entry, is Mathlib's product. -/
theorem ldl_eq [Enum ι] [LawfulEnum ι] [Fintype ι] [DecidableEq ι]
    (L : ι → ι → ℚ) (D : ι → ℚ) :
    ldl L D = ofMat (asMat L * Matrix.diagonal D * (asMat L)ᵀ) := by
  funext i j
  change ldl L D i j = (asMat L * Matrix.diagonal D * (asMat L)ᵀ) i j
  rw [Matrix.mul_apply]
  simp only [ldl, dot_eq, dotProduct, Matrix.mul_diagonal, Matrix.transpose_apply]

/-- **The light `LDLᵀ` certificate is `Englib.PSDCert`.** -/
theorem psdCert_iff [Enum ι] [LawfulEnum ι] [Fintype ι] [DecidableEq ι]
    {M L : ι → ι → ℚ} {D : ι → ℚ} :
    MatQ.PSDCert M L D ↔ Englib.PSDCert (asMat M) (asMat L) D := by
  simp only [MatQ.PSDCert, Englib.PSDCert]
  rw [ldl_eq]
  exact and_congr same_iff nonneg_iff

end MatQ

end Englib
