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
of squares for the second-order cone, a factorisation for a matrix.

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

/-- The inner product of two points of a factor of the cone is nonnegative. -/
lemma Cone.inner_nonneg {s : ℕ → ℚ} {x : ℕ → ℝ} {o : ℕ} {f : Factor} {c : Cone}
    (hs : c.holds s o f = true) (hx : c.Mem x o) :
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
    simp only [Cone.holds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.mem_range] at hs
    obtain ⟨hD, hS⟩ := hs
    have he : ∑ t ∈ range (d * d), (s (o + t) : ℝ) * x (o + t) =
        ∑ k ∈ range d, (f.D k : ℝ) *
          ∑ i ∈ range d, ∑ j ∈ range d, (f.L i k : ℝ) * x (o + i * d + j) * f.L j k := by
      have expand : ∀ i ∈ range d, ∀ j ∈ range d,
          (s (o + (i * d + j)) : ℝ) * x (o + (i * d + j)) =
            ∑ k ∈ range d, (f.D k : ℝ) * ((f.L i k : ℝ) * x (o + i * d + j) * f.L j k) := by
        intro i hi j hj
        rw [show o + (i * d + j) = o + i * d + j by omega,
          hS i (mem_range.1 hi) j (mem_range.1 hj), Factor.entry, sum_list_range]
        rw [Rat.cast_sum, Finset.sum_mul]
        refine sum_congr rfl fun k _ => ?_
        push_cast
        ring
      rw [sum_range_matrix (fun t => (s (o + t) : ℝ) * x (o + t)) d d]
      rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => expand i hi j hj]
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      exact sum_congr rfl fun k _ => by simp only [mul_sum]
    change 0 ≤ ∑ t ∈ range (d * d), (s (o + t) : ℝ) * x (o + t)
    rw [he]
    refine sum_nonneg fun k hk => mul_nonneg (by exact_mod_cast hD k (mem_range.1 hk)) ?_
    exact hx.2 fun i => f.L i k

lemma inner_nonneg_all {s : ℕ → ℚ} {x : ℕ → ℝ} : ∀ {cs : List Cone} {o : ℕ} {fs : List Factor},
    holdsAll s cs o fs = true → MemAll x cs o →
      0 ≤ ∑ t ∈ range (dimAll cs), (s (o + t) : ℝ) * x (o + t)
  | [], o, fs, _, _ => by simp [dimAll]
  | c :: cs, o, fs, hs, hx => by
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
    {y : List ℚ} {fs : List Factor} {a : Array ℚ} (ha : a.size = P.c.size)
    (hk : holdsAll (fun j => (slackFrom a P.rows y).getD j 0) P.cones 0 fs = true) :
    0 ≤ ∑ j ∈ range P.c.size, (a.getD j 0 : ℝ) * x j - objective P.rows y := by
  obtain ⟨hn, hr⟩ := P.inRange_spec h
  have := inner_nonneg_all hk hx.2
  simp only [zero_add] at this
  rwa [← hn, sum_slackFrom P.rows y a ha hr hx.1] at this

/-- **Lower bound**: no feasible point costs less. -/
theorem Program.lower_sound (h : P.inRange = true) {y : List ℚ} {fs : List Factor} {bound : ℚ}
    (hy : P.lowerOk y fs bound = true) {x : ℕ → ℝ} (hx : P.Feasible x) :
    (bound : ℝ) ≤ P.cost x := by
  simp only [Program.lowerOk, Bool.and_eq_true, decide_eq_true_eq] at hy
  have := P.slack_nonneg h hx rfl hy.1
  have hb : (bound : ℝ) ≤ objective P.rows y := by exact_mod_cast hy.2
  unfold Program.cost
  linarith

/-- **Infeasibility**: no point satisfies the equations in the cones. -/
theorem Program.infeasible_sound (h : P.inRange = true) {y : List ℚ} {fs : List Factor}
    (hy : P.infeasibleOk y fs = true) (x : ℕ → ℝ) : ¬ P.Feasible x := by
  intro hx
  simp only [Program.infeasibleOk, Bool.and_eq_true, decide_eq_true_eq] at hy
  have := P.slack_nonneg h hx (by rw [Array.size_replicate]) hy.1
  have hb : (0 : ℝ) < objective P.rows y := by exact_mod_cast hy.2
  have hz : ∑ j ∈ range P.c.size, ((Array.replicate P.c.size (0 : ℚ)).getD j 0 : ℝ) * x j = 0 :=
    sum_eq_zero fun j hj => by
      simp [Array.getD_eq_getD_getElem?, mem_range.1 hj]
  linarith

end Englib.ConeProgram
