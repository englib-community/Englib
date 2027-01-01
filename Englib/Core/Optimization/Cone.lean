/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Optimization.Cone.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Duality bounds of linear, second-order cone and semidefinite programs

A cone program asks for the cheapest `x` that satisfies linear equations and lies in a product of
cones: nonnegative coordinates (a linear program), second-order cones and positive semidefinite
matrices. A solver's answer `x` shows what can be had; that nothing cheaper exists is shown by a
dual point `y` with `c − Aᵀy` in the same cones, because then `c · x − b · y = (c − Aᵀy) · x ≥ 0`
(`Program.lower_sound`). A dual ray shows that no `x` exists at all (`Program.infeasible_sound`).
All three cones are their own duals, and each membership is checked with fractions: a comparison
of squares for the second-order cone, a fraction-free elimination for a matrix (E. H. Bareiss,
*Math. Comp.* 22, 1968), whose soundness is `bareiss_sound`.

The theory is that of conic duality (S. Boyd and L. Vandenberghe, *Convex Optimization*, 2004,
chapters 4 and 5). It does not cover: that the program is the model of anything; cones other than
these three (exponential, power).

## Field

490304 (Optimisation).

## Summary

- Contents: bounds and infeasibility of linear, second-order cone and semidefinite programs
- Results: **a dual point in the cones shows that no feasible point costs less than the bound**
-/

@[expose] public section

namespace Englib.ConeProgram

open Finset
open scoped MatrixOrder

/-- The real point is in the factor of the cone whose coordinates start at `o`. -/
def Cone.Mem (x : ℕ → ℝ) (o : ℕ) : Cone → Prop
  | .nonneg k => ∀ j < k, 0 ≤ x (o + j)
  | .soc k => 0 ≤ x o ∧ ∑ j ∈ range (k - 1), x (o + 1 + j) ^ 2 ≤ x o ^ 2
  | .psd d => (∀ i < d, ∀ j < d, x (o + i * d + j) = x (o + j * d + i)) ∧
      ∀ v : ℕ → ℝ, 0 ≤ ∑ i ∈ range d, ∑ j ∈ range d, v i * x (o + i * d + j) * v j

/-- The real point is in the product of the cones from `o` on. -/
def MemAll (x : ℕ → ℝ) : List Cone → ℕ → Prop
  | [], _ => True
  | c :: cs, o => c.Mem x o ∧ MemAll x cs (o + c.dim)

lemma sum_list_range (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ j ∈ range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, sum_range_succ, ← ih]; simp

lemma sum_range_matrix (f : ℕ → ℝ) (d e : ℕ) :
    ∑ t ∈ range (e * d), f t = ∑ i ∈ range e, ∑ j ∈ range d, f (i * d + j) := by
  induction e with
  | zero => simp
  | succ e ih => rw [sum_range_succ, ← ih, Nat.succ_mul, sum_range_add]

lemma entry_table {d i j : ℕ} {f : ℕ → ℕ → ℤ} (hi : i < d) (hj : j < d) :
    entry (table d f) i j = f i j := by
  simp [entry, table, Array.getD_eq_getD_getElem?, hi, hj]

/-- The quadratic form of the matrix at `x`. -/
noncomputable def form (d : ℕ) (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range d, ∑ j ∈ range d, x i * M i j * x j

/-- The form of a symmetric matrix, with the first row and column apart. -/
lemma form_succ {d : ℕ} {M : ℕ → ℕ → ℝ} (hM : ∀ i < d + 1, ∀ j < d + 1, M i j = M j i)
    (x : ℕ → ℝ) : form (d + 1) M x = M 0 0 * x 0 ^ 2 +
      2 * x 0 * (∑ j ∈ range d, M 0 (j + 1) * x (j + 1)) +
      form d (fun i j => M (i + 1) (j + 1)) fun i => x (i + 1) := by
  have col : ∀ i ∈ range d, x (i + 1) * M (i + 1) 0 * x 0 = x 0 * (M 0 (i + 1) * x (i + 1)) :=
    fun i hi => by
      have := mem_range.1 hi
      rw [hM (i + 1) (by omega) 0 (Nat.succ_pos _)]; ring
  have row : ∀ j ∈ range d, x 0 * M 0 (j + 1) * x (j + 1) = x 0 * (M 0 (j + 1) * x (j + 1)) :=
    fun j _ => by ring
  unfold form
  rw [sum_range_succ', sum_range_succ']
  simp only [sum_range_succ' _ d]
  rw [sum_add_distrib, sum_congr rfl col, sum_congr rfl row, ← mul_sum]
  ring

/-- **The elimination is sound**: a symmetric matrix that passes it has a nonnegative form. -/
theorem bareiss_sound : ∀ (d : ℕ) (prev : ℤ) (M : Array (Array ℤ)), 0 < prev →
    (∀ i < d, ∀ j < d, entry M i j = entry M j i) → bareiss d prev M = true →
    ∀ x : ℕ → ℝ, 0 ≤ form d (fun i j => (entry M i j : ℝ)) x
  | 0, _, _, _, _, _, x => by simp [form]
  | d + 1, prev, M, hprev, hsym, h, x => by
    have hs : ∀ i < d + 1, ∀ j < d + 1, (entry M i j : ℝ) = entry M j i := fun i hi j hj => by
      rw [hsym i hi j hj]
    rw [form_succ hs]
    set L := ∑ j ∈ range d, (entry M 0 (j + 1) : ℝ) * x (j + 1) with hL
    rw [bareiss] at h
    dsimp only at h
    split at h
    case isTrue => exact absurd h (by simp)
    case isFalse hneg =>
    split at h
    case isTrue hz =>
      rw [Bool.and_eq_true, List.all_eq_true] at h
      have hL0 : L = 0 := sum_eq_zero fun j hj => by
        rw [of_decide_eq_true (h.1 j (List.mem_range.2 (mem_range.1 hj))), Int.cast_zero,
          zero_mul]
      have ih := bareiss_sound d prev _ hprev (fun i hi j hj => by
        rw [entry_table hi hj, entry_table hj hi, hsym _ (by omega) _ (by omega)]) h.2
        fun i => x (i + 1)
      have same : form d (fun i j => (entry (table d fun i j => entry M (i + 1) (j + 1)) i j : ℝ))
          (fun i => x (i + 1)) =
          form d (fun i j => (entry M (i + 1) (j + 1) : ℝ)) fun i => x (i + 1) :=
        sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
          dsimp only
          rw [entry_table (mem_range.1 hi) (mem_range.1 hj)]
      rw [hz, hL0, Int.cast_zero, zero_mul, mul_zero, zero_add, zero_add, ← same]
      exact ih
    case isFalse hz =>
      have hp : 0 < entry M 0 0 := by omega
      rw [Bool.and_eq_true] at h
      obtain ⟨hdiv, hnext⟩ := h
      set p := entry M 0 0 with hpdef
      set next := table d fun i j =>
        (p * entry M (i + 1) (j + 1) - entry M (i + 1) 0 * entry M 0 (j + 1)) / prev with hnx
      have exact_ : ∀ i < d, ∀ j < d, entry next i j * prev =
          p * entry M (i + 1) (j + 1) - entry M (i + 1) 0 * entry M 0 (j + 1) :=
        fun i hi j hj => of_decide_eq_true
          (List.all_eq_true.1 (List.all_eq_true.1 hdiv i (List.mem_range.2 hi)) j
            (List.mem_range.2 hj))
      have nsym : ∀ i < d, ∀ j < d, entry next i j = entry next j i := fun i hi j hj => by
        rw [hnx, entry_table hi hj, entry_table hj hi, hsym (i + 1) (by omega) (j + 1) (by omega),
          hsym (i + 1) (by omega) 0 (by omega), hsym 0 (by omega) (j + 1) (by omega),
          mul_comm (entry M 0 (i + 1))]
      have ih := bareiss_sound d p next hp nsym hnext fun i => x (i + 1)
      -- `prev · next = p · rest − column · row`, summed against `x`
      have sum_next : (prev : ℝ) * form d (fun i j => (entry next i j : ℝ)) (fun i => x (i + 1)) =
          (p : ℝ) * form d (fun i j => (entry M (i + 1) (j + 1) : ℝ)) (fun i => x (i + 1)) -
            L ^ 2 := by
        have sq : L ^ 2 = ∑ i ∈ range d, ∑ j ∈ range d,
            x (i + 1) * ((entry M (i + 1) 0 : ℝ) * entry M 0 (j + 1)) * x (j + 1) := by
          rw [pow_two, hL, sum_mul_sum]
          refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
          have := mem_range.1 hi
          rw [hs (i + 1) (by omega) 0 (Nat.succ_pos _)]
          ring
        rw [sq]
        unfold form
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j hj => ?_
        have he := congrArg (fun z : ℤ => (z : ℝ)) (exact_ i (mem_range.1 hi) j (mem_range.1 hj))
        push_cast at he
        linear_combination x (i + 1) * x (j + 1) * he
      set S := form d (fun i j => (entry M (i + 1) (j + 1) : ℝ)) fun i => x (i + 1)
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have hprev' : (0 : ℝ) < prev := by exact_mod_cast hprev
      have key : 0 ≤ (p : ℝ) * ((p : ℝ) * x 0 ^ 2 + 2 * x 0 * L + S) := by
        have : (p : ℝ) * ((p : ℝ) * x 0 ^ 2 + 2 * x 0 * L + S) =
            ((p : ℝ) * x 0 + L) ^ 2 +
              (prev : ℝ) * form d (fun i j => (entry next i j : ℝ)) (fun i => x (i + 1)) := by
          rw [sum_next]; ring
        rw [this]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hprev'.le ih)
      exact nonneg_of_mul_nonneg_right key hp'

/-- A matrix block that passes is symmetric with a nonnegative form. -/
lemma psdBlock_sound {s : ℕ → ℚ} {o d : ℕ} (h : psdBlock s o d = true) :
    (∀ i < d, ∀ j < d, s (o + i * d + j) = s (o + j * d + i)) ∧
      ∀ v : ℕ → ℝ, 0 ≤ ∑ i ∈ range d, ∑ j ∈ range d, v i * s (o + i * d + j) * v j := by
  simp only [psdBlock, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hden, hall⟩, hb⟩ := h
  set den := blockDen s o d with hdd
  set M := table d fun i j => (s (o + i * d + j) * den).num with hM
  have at_ : ∀ i < d, ∀ j < d, (entry M i j : ℚ) = s (o + i * d + j) * den ∧
      entry M i j = entry M j i := fun i hi j hj => by
    have := List.all_eq_true.1 (List.all_eq_true.1 hall i (List.mem_range.2 hi)) j
      (List.mem_range.2 hj)
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have hd : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hden.ne'
  refine ⟨fun i hi j hj => ?_, fun v => ?_⟩
  · refine mul_right_cancel₀ hd ?_
    rw [← (at_ i hi j hj).1, ← (at_ j hj i hi).1, (at_ i hi j hj).2]
  have hf := bareiss_sound d 1 M one_pos (fun i hi j hj => (at_ i hi j hj).2) hb v
  have hd' : (0 : ℝ) < den := by exact_mod_cast hden
  have eq : form d (fun i j => (entry M i j : ℝ)) v =
      (den : ℝ) * ∑ i ∈ range d, ∑ j ∈ range d, v i * s (o + i * d + j) * v j := by
    unfold form
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := congrArg (fun q : ℚ => (q : ℝ)) (at_ i (mem_range.1 hi) j (mem_range.1 hj)).1
    push_cast at this
    dsimp only
    rw [this]
    ring
  rw [eq] at hf
  exact nonneg_of_mul_nonneg_right hf hd'

/-- The inner product of two points of a factor of the cone is nonnegative. -/
lemma Cone.inner_nonneg {s : ℕ → ℚ} {x : ℕ → ℝ} {o : ℕ} {c : Cone}
    (hs : c.holds s o = true) (hx : c.Mem x o) :
    0 ≤ ∑ t ∈ range c.dim, (s (o + t) : ℝ) * x (o + t) := by
  cases c with
  | nonneg k =>
    refine sum_nonneg fun t ht => ?_
    have h := of_decide_eq_true (List.all_eq_true.1 hs t (List.mem_range.2 (mem_range.1 ht)))
    exact mul_nonneg (by exact_mod_cast h) (hx t (mem_range.1 ht))
  | soc k =>
    cases k with
    | zero => simp [Cone.holds] at hs
    | succ k =>
      simp only [Cone.holds, Bool.and_eq_true, decide_eq_true_eq, sum_list_range] at hs
      obtain ⟨h0, h2⟩ := hs
      obtain ⟨x0, x2⟩ := hx
      rw [Nat.add_sub_cancel] at x2
      have hs0 : (0 : ℝ) ≤ s o := by exact_mod_cast h0
      have hs2 : ∑ j ∈ range k, (s (o + 1 + j) : ℝ) ^ 2 ≤ (s o : ℝ) ^ 2 := by
        have := (Rat.cast_le (K := ℝ)).2 h2
        rw [Rat.cast_sum, Rat.cast_mul] at this
        simpa only [pow_two, Rat.cast_mul] using this
      set P := ∑ j ∈ range k, (s (o + 1 + j) : ℝ) * x (o + 1 + j) with hP
      have cs := sum_mul_sq_le_sq_mul_sq (range k) (fun j => (s (o + 1 + j) : ℝ))
        (fun j => x (o + 1 + j))
      have hprod : P ^ 2 ≤ ((s o : ℝ) * x o) ^ 2 := by
        rw [mul_pow]
        exact cs.trans (mul_le_mul hs2 x2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
      have hP' := (abs_le_of_sq_le_sq' hprod (mul_nonneg hs0 x0)).1
      have he : ∑ t ∈ range (k + 1), (s (o + t) : ℝ) * x (o + t) = (s o : ℝ) * x o + P := by
        rw [sum_range_succ', add_comm, add_zero]
        congr 1
        exact sum_congr rfl fun j _ => by rw [show o + (j + 1) = o + 1 + j by omega]
      change 0 ≤ ∑ t ∈ range (k + 1), (s (o + t) : ℝ) * x (o + t)
      rw [he]
      linarith
  | psd d =>
    obtain ⟨hsym, hs⟩ := psdBlock_sound (by simpa only [Cone.holds] using hs)
    obtain ⟨-, hx⟩ := hx
    -- with `S = R R` for the symmetric root `R`, `⟨S, X⟩` is the sum of the form of `X` at the
    -- columns of `R`
    set A := Matrix.of fun i j : Fin d => (s (o + i * d + j) : ℝ) with hA
    have hS : A.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
      · ext i j
        simp only [hA, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
        rw [hsym j j.isLt i i.isLt]
      have := hs fun k => if h : k < d then v ⟨k, h⟩ else 0
      simp only [sum_range, Fin.is_lt, ↓reduceDIte, Fin.eta] at this
      refine this.trans_eq ?_
      simp only [hA, dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, mul_sum, mul_assoc]
    set R := CFC.sqrt A with hR
    have hmul : R * R = A := CFC.sqrt_mul_sqrt_self A hS.nonneg
    have hsymR : ∀ i j : Fin d, R j i = R i j := fun i j => by
      have := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.apply i j
      simpa using this
    have hent : ∀ i j : Fin d, (s (o + i * d + j) : ℝ) = ∑ k, R i k * R j k := fun i j => by
      have := congrFun (congrFun hmul i) j
      rw [Matrix.mul_apply] at this
      rw [show (s (o + i * d + j) : ℝ) = A i j from rfl, ← this]
      exact sum_congr rfl fun k _ => by rw [hsymR j k]
    have col : ∀ k : Fin d, 0 ≤ ∑ i : Fin d, ∑ j : Fin d, R i k * x (o + i * d + j) * R j k := by
      intro k
      have := hx fun n => if h : n < d then R ⟨n, h⟩ k else 0
      simpa only [sum_range, Fin.is_lt, ↓reduceDIte, Fin.eta] using this
    change 0 ≤ ∑ t ∈ range (d * d), (s (o + t) : ℝ) * x (o + t)
    have eq : ∑ t ∈ range (d * d), (s (o + t) : ℝ) * x (o + t) =
        ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, R i k * x (o + i * d + j) * R j k := by
      rw [sum_range_matrix (fun t => (s (o + t) : ℝ) * x (o + t)) d d]
      simp only [sum_range]
      rw [show (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, R i k * x (o + i * d + j) * R j k) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, R i k * x (o + i * d + j) * R j k from by
        rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [show o + (↑i * d + ↑j) = o + ↑i * d + ↑j by omega, hent, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [eq]
    exact sum_nonneg fun k _ => col k

lemma inner_nonneg_all {s : ℕ → ℚ} {x : ℕ → ℝ} : ∀ {cs : List Cone} {o : ℕ},
    holdsAll s cs o = true → MemAll x cs o →
      0 ≤ ∑ t ∈ range (dimAll cs), (s (o + t) : ℝ) * x (o + t)
  | [], o, _, _ => by simp [dimAll]
  | c :: cs, o, hs, hx => by
    simp only [holdsAll, Bool.and_eq_true] at hs
    have h1 := Cone.inner_nonneg hs.1 hx.1
    have h2 := inner_nonneg_all hs.2 hx.2
    rw [show dimAll (c :: cs) = c.dim + dimAll cs by simp [dimAll], sum_range_add]
    refine add_nonneg h1 (h2.trans_eq (sum_congr rfl fun t _ => ?_))
    rw [show o + c.dim + t = o + (c.dim + t) by omega]

/-- `row · x` at a real point. -/
noncomputable def dotR (x : ℕ → ℝ) (row : List (ℕ × ℚ)) : ℝ :=
  (row.map fun t => (t.2 : ℝ) * x t.1).sum

lemma takeAway_size (v : ℚ) : ∀ (row : List (ℕ × ℚ)) (a : Array ℚ),
    (takeAway a v row).size = a.size
  | [], _ => rfl
  | _ :: rest, a => by rw [takeAway, takeAway_size v rest, Array.size_modify]

lemma sum_takeAway (x : ℕ → ℝ) (v : ℚ) (n : ℕ) : ∀ (row : List (ℕ × ℚ)) (a : Array ℚ),
    a.size = n → (∀ t ∈ row, t.1 < n) →
    ∑ j ∈ range n, ((takeAway a v row).getD j 0 : ℝ) * x j =
      ∑ j ∈ range n, (a.getD j 0 : ℝ) * x j - v * dotR x row
  | [], a, _, _ => by simp [takeAway, dotR]
  | (j, q) :: rest, a, ha, hr => by
    have hj : j < n := hr _ List.mem_cons_self
    rw [takeAway, sum_takeAway x v n rest _ (by rw [Array.size_modify, ha])
      fun t ht => hr t (List.mem_cons_of_mem _ ht)]
    have one : ∑ i ∈ range n, ((a.modify j (· - v * q)).getD i 0 : ℝ) * x i =
        ∑ i ∈ range n, (a.getD i 0 : ℝ) * x i - v * q * x j := by
      have : ∀ i ∈ range n, ((a.modify j (· - v * q)).getD i 0 : ℝ) * x i =
          (a.getD i 0 : ℝ) * x i - (if j = i then (v : ℝ) * q * x i else 0) := by
        intro i hi
        have hi' : i < a.size := by rw [ha]; exact mem_range.1 hi
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify,
          Array.getElem?_eq_getElem hi']
        split
        · simp only [Option.map_some, Option.getD_some]
          push_cast
          ring
        · simp
      rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_range.2 hj)]
    rw [one]
    simp only [dotR, List.map_cons, List.sum_cons]
    ring

/-- Weak duality: what the slack gives at `x`. -/
lemma sum_slackFrom {x : ℕ → ℝ} {n : ℕ} :
    ∀ (rows : List (List (ℕ × ℚ) × ℚ)) (y : List ℚ) (a : Array ℚ), a.size = n →
    (∀ r ∈ rows, ∀ t ∈ r.1, t.1 < n) → (∀ r ∈ rows, dotR x r.1 = r.2) →
    ∑ j ∈ range n, ((slackFrom a rows y).getD j 0 : ℝ) * x j =
      ∑ j ∈ range n, (a.getD j 0 : ℝ) * x j - objective rows y
  | [], y, a, _, _, _ => by simp [slackFrom, objective]
  | r :: rows, [], a, _, _, _ => by simp [slackFrom, objective]
  | r :: rows, v :: ys, a, ha, hr, he => by
    rw [slackFrom, objective, sum_slackFrom rows ys _ (by rw [takeAway_size, ha])
      (fun q hq => hr q (List.mem_cons_of_mem _ hq)) fun q hq => he q (List.mem_cons_of_mem _ hq),
      sum_takeAway x v n r.1 a ha (hr r List.mem_cons_self), he r List.mem_cons_self]
    push_cast
    ring

/-- A real point satisfies the equations and lies in the cones. -/
def Program.Feasible (P : Program) (x : ℕ → ℝ) : Prop :=
  (∀ r ∈ P.rows, dotR x r.1 = r.2) ∧ MemAll x P.cones 0

/-- The cost of a real point. -/
noncomputable def Program.cost (P : Program) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range P.c.size, (P.c.getD j 0 : ℝ) * x j

variable {P : Program}

lemma Program.inRange_spec (h : P.inRange = true) :
    P.c.size = dimAll P.cones ∧ ∀ r ∈ P.rows, ∀ t ∈ r.1, t.1 < P.c.size := by
  simp only [Program.inRange, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h

/-- The slack of a dual point has a nonnegative inner product with a feasible point. -/
lemma Program.slack_nonneg (h : P.inRange = true) {x : ℕ → ℝ} (hx : P.Feasible x)
    {y : List ℚ} {a : Array ℚ} (ha : a.size = P.c.size)
    (hk : holdsAll (fun j => (slackFrom a P.rows y).getD j 0) P.cones 0 = true) :
    0 ≤ ∑ j ∈ range P.c.size, (a.getD j 0 : ℝ) * x j - objective P.rows y := by
  obtain ⟨hn, hr⟩ := P.inRange_spec h
  have := inner_nonneg_all hk hx.2
  simp only [zero_add] at this
  rwa [← hn, sum_slackFrom P.rows y a ha hr hx.1] at this

/-- **Lower bound**: no feasible point costs less. -/
theorem Program.lower_sound (h : P.inRange = true) {y : List ℚ} {bound : ℚ}
    (hy : P.lowerOk y bound = true) {x : ℕ → ℝ} (hx : P.Feasible x) :
    (bound : ℝ) ≤ P.cost x := by
  simp only [Program.lowerOk, Bool.and_eq_true, decide_eq_true_eq] at hy
  have := P.slack_nonneg h hx rfl hy.1
  have hb : (bound : ℝ) ≤ objective P.rows y := by exact_mod_cast hy.2
  unfold Program.cost
  linarith

/-- **Infeasibility**: no point satisfies the equations in the cones. -/
theorem Program.infeasible_sound (h : P.inRange = true) {y : List ℚ}
    (hy : P.infeasibleOk y = true) (x : ℕ → ℝ) : ¬ P.Feasible x := by
  intro hx
  simp only [Program.infeasibleOk, Bool.and_eq_true, decide_eq_true_eq] at hy
  have := P.slack_nonneg h hx (by rw [Array.size_replicate]) hy.1
  have hb : (0 : ℝ) < objective P.rows y := by exact_mod_cast hy.2
  have hz : ∑ j ∈ range P.c.size, ((Array.replicate P.c.size (0 : ℚ)).getD j 0 : ℝ) * x j = 0 :=
    sum_eq_zero fun j hj => by
      simp [Array.getD_eq_getD_getElem?, mem_range.1 hj]
  linarith

end Englib.ConeProgram
