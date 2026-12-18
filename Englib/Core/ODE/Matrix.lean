/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ODE.Matrix.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.ODE.Path

/-!
# Trajectories in new coordinates, checked with slope tables

`Englib.Core.ODE.Coord` checks a system in new coordinates `w = Q x` by rewriting every equation
in `w`. With `n` state values each rewritten equation is about `n²` times bigger, so large systems
get slow.

Here the equations are never rewritten. On each step the checker works out the slope ranges of
the original equations once (a table `S`, one range per equation and state value), and then the
table `Q S P`: the slope ranges of the system in the new coordinates. The rate check reads that
table. The result is the same kind of bound, for much less work.

## Main definitions

* `ODEMatrix.prodLo`, `ODEMatrix.prodHi`: the ranges of the table `Q S P`.
* `ODEMatrix.rateM`: how fast an error can grow in the new coordinates, from that table.
* `ODEMatrix.StepOkM`, `ODEMatrix.TrajOkM`: the checks of a step and of a trajectory.

## Main statements

* `ODEMatrix.quad_le`: **a matrix with entries in given ranges pushes a vector `g` outwards by at
  most `μ |g|²`**.
* `ODEMatrix.step_boundM`: **on a checked step, every true solution stays near the path**.
* `ODEMatrix.within_limitsM`: **every true solution stays within the limits**.

## Tags

ordinary differential equation, change of coordinates, logarithmic norm, interval matrix
-/

@[expose] public section

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}


end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

open Set

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : ℕ}

/-! ### Ranges of products -/

lemma term_mem (c : ℚ) {S : Interval ℚ} {σ : ℝ} (h : Interval.Mem σ (Formula.toR S)) :
    ((termLo c S : ℚ) : ℝ) ≤ c * σ ∧ (c : ℝ) * σ ≤ ((termHi c S : ℚ) : ℝ) := by
  have h1 : ((S.lo : ℚ) : ℝ) ≤ σ := h.1
  have h2 : σ ≤ ((S.hi : ℚ) : ℝ) := h.2
  simp only [termLo, termHi]
  push_cast
  rcases le_total 0 (c : ℝ) with hc | hc
  · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩

/-- The slope table of the equations on a box (a missing range counts as `[0, 0]`; the checks
require every range to exist). -/
def slopeTab (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (i j : Fin n) : Interval ℚ :=
  (Formula.slope bx j (fs i)).getD ⟨0, 0⟩

/-- The checker's `slopeTabQ` (over `ℚ`, in `Defs`) is `slopeTab`. -/
theorem slopeTabQ_eq (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (i j : Fin n) :
    slopeTabQ fs bx i j = slopeTab fs bx i j :=
  by simp only [slopeTabQ, slopeTab, Englib.Formula.slopeQ_eq]

/-- Low end of entry `(i, j)` of `Q S P`. -/
def prodLo (Q : Fin n → Fin n → ℚ) (S : Fin n → Fin n → Interval ℚ) (P : Fin n → Fin n → ℚ)
    (i j : Fin n) : ℚ :=
  ∑ k, ∑ l, termLo (Q i k * P l j) (S k l)

/-- The checker's `prodLoQ` (over `ℚ`, in `Defs`) is `prodLo`. -/
theorem prodLoQ_eq (Q : Fin n → Fin n → ℚ) (S : Fin n → Fin n → Interval ℚ)
    (P : Fin n → Fin n → ℚ) (i j : Fin n) :
    prodLoQ Q S P i j = prodLo Q S P i j := by simp only [prodLoQ, prodLo, Fin.sum_ofFn]

/-- High end of entry `(i, j)` of `Q S P`. -/
def prodHi (Q : Fin n → Fin n → ℚ) (S : Fin n → Fin n → Interval ℚ) (P : Fin n → Fin n → ℚ)
    (i j : Fin n) : ℚ :=
  ∑ k, ∑ l, termHi (Q i k * P l j) (S k l)

/-- The checker's `prodHiQ` (over `ℚ`, in `Defs`) is `prodHi`. -/
theorem prodHiQ_eq (Q : Fin n → Fin n → ℚ) (S : Fin n → Fin n → Interval ℚ)
    (P : Fin n → Fin n → ℚ) (i j : Fin n) :
    prodHiQ Q S P i j = prodHi Q S P i j := by simp only [prodHiQ, prodHi, Fin.sum_ofFn]

/-- If `σ` has its entries in the table `S`, then `Q σ P` has its entries in `Q S P`. -/
lemma prod_mem (Q : Fin n → Fin n → ℚ) {S : Fin n → Fin n → Interval ℚ} (P : Fin n → Fin n → ℚ)
    {σ : Fin n → Fin n → ℝ} (hσ : ∀ k l, Interval.Mem (σ k l) (Formula.toR (S k l))) (i j : Fin n) :
    ((prodLo Q S P i j : ℚ) : ℝ) ≤ ∑ k, ∑ l, ((Q i k * P l j : ℚ) : ℝ) * σ k l ∧
      ∑ k, ∑ l, ((Q i k * P l j : ℚ) : ℝ) * σ k l ≤ ((prodHi Q S P i j : ℚ) : ℝ) := by
  simp only [prodLo, prodHi]
  push_cast
  constructor
  · exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
      have := (term_mem (Q i k * P l j) (hσ k l)).1
      push_cast at this; exact this
  · exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
      have := (term_mem (Q i k * P l j) (hσ k l)).2
      push_cast at this; exact this

/-! ### The rate -/

/-- How much values `i` and `j` push each other apart, from ranges `lo`, `hi` of a matrix: the
largest size of `A i j + A j i` (`0` for `j = i`). -/
def push (lo hi : Fin n → Fin n → ℚ) (i j : Fin n) : ℚ :=
  if j = i then 0 else max |lo i j + lo j i| |hi i j + hi j i|

/-- The checker's `pushQ` (over `ℚ`, in `Defs`) is `push`. -/
theorem pushQ_eq (lo hi : Fin n → Fin n → ℚ) (i j : Fin n) :
    pushQ lo hi i j = push lo hi i j := by simp only [pushQ, push, Rat.abs_eq_abs]

lemma push_comm (lo hi : Fin n → Fin n → ℚ) (i j : Fin n) : push lo hi i j = push lo hi j i := by
  unfold push
  by_cases h : j = i
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false, add_comm (lo i j), add_comm (hi i j)]

/-- How fast value `i` can move away: the high end of `A i i` plus half the pushes. -/
def rateOf (lo hi : Fin n → Fin n → ℚ) (i : Fin n) : ℚ := hi i i + (∑ j, push lo hi i j) / 2

/-- The checker's `rateOfQ` (over `ℚ`, in `Defs`) is `rateOf`. -/
theorem rateOfQ_eq (lo hi : Fin n → Fin n → ℚ) (i : Fin n) :
    rateOfQ lo hi i = rateOf lo hi i := by simp only [rateOfQ, rateOf, pushQ_eq, Fin.sum_ofFn]

/-- **A matrix `A` with entries in the ranges `lo`, `hi` pushes `g` outwards by at most
`μ |g|²`**, when every `rateOf` is at most `μ`. -/
theorem quad_le {lo hi : Fin n → Fin n → ℚ} {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, ((lo i j : ℚ) : ℝ) ≤ A i j ∧ A i j ≤ ((hi i j : ℚ) : ℝ)) {μ : ℚ}
    (hμ : ∀ i, rateOf lo hi i ≤ μ) (g : Fin n → ℝ) :
    ∑ i, g i * ∑ j, A i j * g j ≤ μ * ∑ i, g i ^ 2 := by
  set c : Fin n → Fin n → ℝ := fun i j => (push lo hi i j : ℝ) with hc
  set T : Fin n → Fin n → ℝ := fun i j => if j = i then 0 else A i j * g i * g j with hT
  have hsplit : ∑ i, g i * ∑ j, A i j * g j = ∑ i, A i i * g i ^ 2 + ∑ i, ∑ j, T i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have : ∀ j, g i * (A i j * g j) = (if j = i then A i i * g i ^ 2 else 0) + T i j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [hT]; ring
      · simp [hT, hj]; ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hdiag : ∀ i, A i i * g i ^ 2 ≤ (hi i i : ℝ) * g i ^ 2 := fun i =>
    mul_le_mul_of_nonneg_right (hA i i).2 (sq_nonneg _)
  have hpair : ∀ i j, T i j + T j i ≤ c i j * (g i ^ 2 + g j ^ 2) / 2 := by
    intro i j
    by_cases hj : j = i
    · subst hj; simp [hT, hc, push]
    · have hab : |A i j + A j i| ≤ c i j := by
        simp only [hc, push, hj, ite_false]
        push_cast
        have a1 := hA i j
        have a2 := hA j i
        rw [abs_le]
        constructor
        · have := le_max_left |(lo i j : ℝ) + lo j i| |(hi i j : ℝ) + hi j i|
          have := neg_abs_le ((lo i j : ℝ) + lo j i)
          linarith [a1.1, a2.1]
        · have := le_max_right |(lo i j : ℝ) + lo j i| |(hi i j : ℝ) + hi j i|
          have := le_abs_self ((hi i j : ℝ) + hi j i)
          linarith [a1.2, a2.2]
      have e2 : T i j + T j i = (A i j + A j i) * (g i * g j) := by
        simp only [hT, hj, Ne.symm hj, ite_false]; ring
      rw [e2]
      have hgg : |g i * g j| ≤ (g i ^ 2 + g j ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|g i| - |g j|), sq_abs (g i), sq_abs (g j)]
      calc (A i j + A j i) * (g i * g j) ≤ |(A i j + A j i) * (g i * g j)| := le_abs_self _
        _ = |A i j + A j i| * |g i * g j| := abs_mul _ _
        _ ≤ c i j * ((g i ^ 2 + g j ^ 2) / 2) :=
            mul_le_mul hab hgg (abs_nonneg _) ((abs_nonneg _).trans hab)
        _ = _ := by ring
  have hoff : ∑ i, ∑ j, T i j ≤ ∑ i, g i ^ 2 * ((∑ j, c i j) / 2) := by
    have h2 : 2 * ∑ i, ∑ j, T i j = ∑ i, ∑ j, (T i j + T j i) := by
      rw [two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
    have h3 : ∑ i, ∑ j, (T i j + T j i) ≤ ∑ i, ∑ j, c i j * (g i ^ 2 + g j ^ 2) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    have h4 : ∑ i, ∑ j, c i j * (g i ^ 2 + g j ^ 2) / 2 = ∑ i, ∑ j, c i j * g i ^ 2 := by
      have h5 : ∑ i, ∑ j, c i j * g j ^ 2 = ∑ i, ∑ j, c i j * g i ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [hc, push_comm lo hi j i]
      have : ∀ i j, c i j * (g i ^ 2 + g j ^ 2) / 2 = (c i j * g i ^ 2 + c i j * g j ^ 2) / 2 :=
        fun i j => by ring
      simp only [this, ← Finset.sum_div, Finset.sum_add_distrib, h5]
      ring
    have h6 : ∑ i, ∑ j, c i j * g i ^ 2 = ∑ i, g i ^ 2 * ∑ j, c i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have h7 : ∑ i, g i ^ 2 * ((∑ j, c i j) / 2) = (∑ i, g i ^ 2 * ∑ j, c i j) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h7, ← h6, ← h4]
    linarith
  rw [hsplit]
  calc ∑ i, A i i * g i ^ 2 + ∑ i, ∑ j, T i j
      ≤ ∑ i, (hi i i : ℝ) * g i ^ 2 + ∑ i, g i ^ 2 * ((∑ j, c i j) / 2) :=
        add_le_add (Finset.sum_le_sum fun i _ => hdiag i) hoff
    _ = ∑ i, ((rateOf lo hi i : ℚ) : ℝ) * g i ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [rateOf, hc]; push_cast; ring
    _ ≤ ∑ i, (μ : ℝ) * g i ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hμ i) (sq_nonneg _)
    _ = μ * ∑ i, g i ^ 2 := by rw [Finset.mul_sum]

/-! ### One step -/

/-- The box of a step: the path, widened in value `j` by `rowAbs P j · R` (a length `R` in the
new coordinates moves value `j` by at most that much). -/
def boxM (P : Fin n → Fin n → ℚ) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym yc y1 : Fin n → ℚ) (R : ℚ) : Array (Interval ℚ) :=
  box n (fun j => lowQ y0 ym yc y1 (rowAbs P j * R) j)
    (fun j => highQ y0 ym yc y1 (rowAbs P j * R) j)
    ⟨a, b⟩ params

/-- The checker's `boxMQ` (over `ℚ`, in `Defs`) is `boxM`. -/
theorem boxMQ_eq (P : Fin n → Fin n → ℚ) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym yc y1 : Fin n → ℚ) (R : ℚ) :
    boxMQ P params a b y0 ym yc y1 R = boxM P params a b y0 ym yc y1 R := by
  simp only [boxMQ, boxM, Englib.ODEPath.lowQQ_eq, Englib.ODEPath.highQQ_eq,
      Englib.ODECoord.rowAbsQ_eq]

/-- The rate in the new coordinates: from the table `Q S P` of the slope table `S` on the box. -/
def rateM (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ)) (i : Fin n) :
    ℚ :=
  rateOf (prodLo Q (slopeTab fs bx) P) (prodHi Q (slopeTab fs bx) P) i

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `rateMQ` (over `ℚ`, in `Defs`) is `rateM`. -/
theorem rateMQ_eq (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ))
    (i : Fin n) :
    rateMQ fs P Q bx i = rateM fs P Q bx i := by
  simp only [rateMQ, rateM, (by ext; simp only [prodLoQ_eq] : @prodLoQ = @prodLo),
      (by ext; simp only [prodHiQ_eq] : @prodHiQ = @prodHi),
      (by ext; simp only [rateOfQ_eq] : @rateOfQ = @rateOf),
      (by ext; simp only [slopeTabQ_eq] : @slopeTabQ = @slopeTab)]

/-- The rate check: every slope range exists and every `rateM` is at most `μ`. -/
def RateOkM (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ)) (μ : ℚ) :
    Prop :=
  (∀ i j : Fin n, (Formula.slope bx j (fs i)).isSome) ∧ ∀ i, rateM fs P Q bx i ≤ μ

/-- The checker's `RateOkMQ` (over `ℚ`, in `Defs`) is `RateOkM`. -/
theorem RateOkMQ_eq (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ))
    (μ : ℚ) :
    RateOkMQ fs P Q bx μ = RateOkM fs P Q bx μ :=
  by simp only [RateOkMQ, RateOkM, rateMQ_eq, Englib.Formula.slopeQ_eq]

lemma look_tabA {α : Type} (d : α) (f : Fin n → Fin n → α) (i j : Fin n) :
    look d (tabA f) i j = f i j := by
  simp [look, tabA, Array.getD]

/-- The rate check, computing the slope table and the table `Q S P` once each. -/
def rateOkB (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ)) (μ : ℚ) :
    Bool :=
  let SA := tabA fun i j => Formula.slope bx j (fs i)
  let St : Fin n → Fin n → Interval ℚ := fun i j => (look none SA i j).getD ⟨0, 0⟩
  let LA := tabA (prodLo Q St P)
  let HA := tabA (prodHi Q St P)
  decide ((∀ i j : Fin n, (look none SA i j).isSome) ∧
    ∀ i, rateOf (n := n) (look 0 LA) (look 0 HA) i ≤ μ)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `rateOkBQ` (over `ℚ`, in `Defs`) is `rateOkB`. -/
theorem rateOkBQ_eq (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ))
    (μ : ℚ) :
    rateOkBQ fs P Q bx μ = rateOkB fs P Q bx μ := by
  simp only [rateOkBQ, rateOkB, (by ext; simp only [prodLoQ_eq] : @prodLoQ = @prodLo),
      (by ext; simp only [prodHiQ_eq] : @prodHiQ = @prodHi),
      (by ext; simp only [rateOfQ_eq] : @rateOfQ = @rateOf),
      (by ext; simp only [Englib.Formula.slopeQ_eq] : @Englib.Formula.slopeQ =
        @Englib.Formula.slope)]

lemma rateOkB_iff (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ))
    (μ : ℚ) : rateOkB fs P Q bx μ = true ↔ RateOkM fs P Q bx μ := by
  have e1 : ∀ (A : Fin n → Fin n → ℚ), look 0 (tabA A) = A := fun A => by
    funext i j; exact look_tabA 0 A i j
  simp only [rateOkB, look_tabA, e1, decide_eq_true_eq, RateOkM, rateM]
  rfl

instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ)) (μ : ℚ) :
    Decidable (RateOkM fs P Q bx μ) := decidable_of_iff _ (rateOkB_iff fs P Q bx μ)

/-- The largest `rateM` over the values, computed with the tables (`none` if a slope range is
missing); used by the checker to choose `μ`. -/
def rateMax (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ)) :
    Option ℚ :=
  let SA := tabA fun i j => Formula.slope bx j (fs i)
  if (List.finRange n).all fun i => (List.finRange n).all fun j => (look none SA i j).isSome then
    let St : Fin n → Fin n → Interval ℚ := fun i j => (look none SA i j).getD ⟨0, 0⟩
    let LA := tabA (prodLo Q St P)
    let HA := tabA (prodHi Q St P)
    some ((List.finRange n).foldl (fun m i => max m (rateOf (n := n) (look 0 LA) (look 0 HA) i))
      (if h : 0 < n then rateOf (n := n) (look 0 LA) (look 0 HA) ⟨0, h⟩ else 0))
  else none

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `rateMaxQ` (over `ℚ`, in `Defs`) is `rateMax`. -/
theorem rateMaxQ_eq (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ)) :
    rateMaxQ fs P Q bx = rateMax fs P Q bx := by
  simp only [rateMaxQ, rateMax, (by ext; simp only [prodLoQ_eq] : @prodLoQ = @prodLo),
      (by ext; simp only [prodHiQ_eq] : @prodHiQ = @prodHi),
      (by ext; simp only [rateOfQ_eq] : @rateOfQ = @rateOf),
      (by ext; simp only [Englib.Formula.slopeQ_eq] : @Englib.Formula.slopeQ =
        @Englib.Formula.slope)]

/-- Entry `i` of the defect in the new coordinates is at most `∑ₖ |Q i k| εₖ`, when the defect
of equation `k` is at most `εₖ`. -/
def defIn (Q : Fin n → Fin n → ℚ) (εv : Fin n → ℚ) (i : Fin n) : ℚ := ∑ k, |Q i k| * εv k

/-- The checker's `defInQ` (over `ℚ`, in `Defs`) is `defIn`. -/
theorem defInQ_eq (Q : Fin n → Fin n → ℚ) (εv : Fin n → ℚ) (i : Fin n) :
    defInQ Q εv i = defIn Q εv i := by simp only [defInQ, defIn, Fin.sum_ofFn, Rat.abs_eq_abs]

/-- The checks of one step in new coordinates: start error `δ > 0` and end error `e` (as lengths in
the new coordinates); defect `εv k` of each equation `k`, and `η`, their length in the new
coordinates (by Pythagoras: `η² ≥ ∑ᵢ defIn²`); rate `K`; radius `R`. -/
def StepOkM (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ) (d : ℕ) (δ : ℚ) (εv : Fin n → ℚ) (η K R e : ℚ) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ η ∧ (∀ k, DefectCut (defF fs a b y0 ym yc y1 k) n params (εv k) d a b) ∧
    ∑ i, defIn Q εv i ^ 2 ≤ η ^ 2 ∧ RateOkM fs P Q (boxM P params a b y0 ym yc y1 R) K ∧
    gbUp δ K η (b - a) ≤ e ∧ δ < R ∧ e < R

/-- The checker's `StepOkMQ` (over `ℚ`, in `Defs`) is `StepOkM`. -/
theorem StepOkMQ_eq (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ) (d : ℕ) (δ : ℚ) (εv : Fin n → ℚ) (η K R e : ℚ) :
    StepOkMQ fs P Q params a b y0 ym yc y1 d δ εv η K R e =
      StepOkM fs P Q params a b y0 ym yc y1 d δ εv η K R e := by
  simp only [StepOkMQ, StepOkM, defInQ_eq, boxMQ_eq, RateOkMQ_eq, Englib.ODEPath.DefectCutQ_eq,
      Englib.ODECheck.gbUpQ_eq, Fin.sum_ofFn]

instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ) (d : ℕ) (δ : ℚ) (εv : Fin n → ℚ) (η K R e : ℚ) :
    Decidable (StepOkM fs P Q params a b y0 ym yc y1 d δ εv η K R e) := by
  unfold StepOkM; infer_instance

/-- A matrix times a moving vector moves with the matrix times the speed. -/
lemma hasDerivWithinAt_mv (M : Fin n → Fin n → ℚ) {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {t : ℝ}
    {s : Set ℝ} (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun u => mv M (v u)) (mv M v') s t := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  simp only [mv]
  exact HasDerivWithinAt.fun_sum fun k _ => ((hasDerivWithinAt_pi.1 hv) k).const_mul _

lemma continuous_mv (M : Fin n → Fin n → ℚ) {v : ℝ → Fin n → ℝ} (hv : Continuous v) :
    Continuous fun u => mv M (v u) := by
  refine continuous_pi fun i => ?_
  simp only [mv]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).comp hv)

lemma continuousOn_mv (M : Fin n → Fin n → ℚ) {v : ℝ → Fin n → ℝ} {s : Set ℝ}
    (hv : ContinuousOn v s) : ContinuousOn (fun u => mv M (v u)) s := by
  refine continuousOn_pi.2 fun i => ?_
  simp only [mv]
  exact continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul ((continuous_apply k).comp_continuousOn hv)

/-- A length `r` in the new coordinates moves value `j` of the state by at most `rowAbs P j · r`. -/
lemma abs_mv_le (P : Fin n → Fin n → ℚ) (g : Fin n → ℝ) (j : Fin n) :
    |mv P g j| ≤ (rowAbs P j : ℝ) * ODE.en g := by
  simp only [mv, rowAbs]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ODE.abs_le_en g k) (abs_nonneg _)

/-- A change of at most `ε` in every state value is a length of at most `allAbs Q · ε` in the new
coordinates. -/
lemma en_mv_le (Q : Fin n → Fin n → ℚ) {g : Fin n → ℝ} {ε : ℝ} (hg : ∀ k, |g k| ≤ ε) :
    ODE.en (mv Q g) ≤ (allAbs Q : ℝ) * ε := by
  refine (ODE.en_le_sum _).trans ?_
  simp only [mv, allAbs]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg k) (abs_nonneg _)

/-- **Pythagoras with ranges**: if every entry `d k` is at most `εv k` in size, and
`∑ᵢ defIn Q εv i² ≤ η²` with `η ≥ 0`, then `Q d` has length at most `η`. -/
lemma en_mv_le_of (Q : Fin n → Fin n → ℚ) {d : Fin n → ℝ} {εv : Fin n → ℚ} {η : ℚ}
    (hd : ∀ k, |d k| ≤ εv k) (hsq : ∑ i, defIn Q εv i ^ 2 ≤ η ^ 2) (hη : 0 ≤ η) :
    ODE.en (mv Q d) ≤ η := by
  have hi : ∀ i, |mv Q d i| ≤ (defIn Q εv i : ℝ) := by
    intro i
    simp only [mv, defIn]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd k) (abs_nonneg _)
  have h2 : ODE.en (mv Q d) ^ 2 ≤ (η : ℝ) ^ 2 := by
    rw [ODE.en_sq]
    have hsq' : ((∑ i, defIn Q εv i ^ 2 : ℚ) : ℝ) ≤ ((η ^ 2 : ℚ) : ℝ) := by exact_mod_cast hsq
    push_cast at hsq'
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsq'
    have := hi i
    have h0 := abs_nonneg (mv Q d i)
    nlinarith [sq_abs (mv Q d i)]
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  nlinarith [ODE.en_nonneg (mv Q d)]

/-- **On a checked step, every true solution that starts within `δ` (a length in the new
coordinates) stays within `max δ e` of the path, and ends within `e` of the last state.** -/
theorem step_boundM {fs : Fin n → Formula} {P Q : Fin n → Fin n → ℚ} (hinv : IsInv P Q)
    {params : Array (Interval ℚ)} {a b : ℚ} {y0 ym yc y1 : Fin n → ℚ} {d : ℕ} {δ : ℚ}
    {εv : Fin n → ℚ}
    {η K R e : ℚ} (h : StepOkM fs P Q params a b y0 ym yc y1 d δ εv η K R e)
    {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (a : ℝ) b))
    (hx : ∀ t ∈ Ico (a : ℝ) b, HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ODE.en (mv Q (x a) - mv Q (toRv y0)) ≤ δ) :
    (∀ t ∈ Icc (a : ℝ) b,
      ODE.en (mv Q (x t) - mv Q (path a b y0 ym yc y1 t)) ≤ max δ e) ∧
      ODE.en (mv Q (x b) - mv Q (toRv y1)) ≤ e := by
  obtain ⟨hab, hδ, hη, hdef, hsq, ⟨hsome, hrate⟩, hgb, hδR, heR⟩ := h
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hR : (0 : ℚ) ≤ R := by linarith
  set y := path a b y0 ym yc y1
  set F : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t w => mv Q (field fs p t (mv P w)) with hF
  have hgb' : gronwallBound δ K (η : ℝ) ((b : ℝ) - a) ≤ e := by
    have := gronwallBound_le_gbUp (K := K) (h := b - a) hδ.le hη
    push_cast at this ⊢
    exact this.trans (by exact_mod_cast hgb)
  have hmax : ∀ t ∈ Icc (a : ℝ) b,
      gronwallBound δ K (η : ℝ) (t - a) ≤ max (δ : ℝ) e := by
    intro t ht
    refine (ODE.gronwallBound_le_max (by linarith [ht.1]) (by linarith [ht.2] :
      t - a ≤ (b : ℝ) - a)).trans ?_
    exact max_le_max le_rfl hgb'
  have hmR : max (δ : ℝ) e < R := by
    rw [max_lt_iff]; constructor <;> exact_mod_cast (by assumption : _ < R)
  have key := ODE.tube_bound_en_path (F := F) (x := fun t => mv Q (x t))
    (y := fun t => mv Q (y t)) (y' := fun t => mv Q (path' a b y0 ym yc y1 t)) (δ := δ) (μ := K)
    (ε := (η : ℝ)) (R := R) (R' := max (δ : ℝ) e) hab'
    (continuous_mv Q (continuous_path a b y0 ym yc y1)).continuousOn
    (fun t _ => hasDerivWithinAt_mv Q (hasDerivAt_path hab y0 ym yc y1 t).hasDerivWithinAt)
    (by exact_mod_cast hδ) (by exact_mod_cast hη) ?_ ?_ hmax hmR (continuousOn_mv Q hc)
    (fun t ht => by
      have := hasDerivWithinAt_mv Q (hx t ht)
      simpa only [hF, mv_mv hinv] using this)
    (by simpa only [y, path_start] using h0)
  · refine ⟨fun t ht => (key t ht).trans (hmax t ht) |>.trans (by simp), ?_⟩
    have := (key b ⟨hab', le_rfl⟩).trans hgb'
    simpa only [y, path_end hab] using this
  · -- The defect: `Q` times the miss of the path.
    intro t ht
    have e1 : F t (mv Q (y t)) - mv Q (path' a b y0 ym yc y1 t) =
        mv Q (field fs p t (y t) - path' a b y0 ym yc y1 t) := by
      simp only [hF, mv_mv hinv, mv_sub]
    rw [e1]
    set d := field fs p t (y t) - path' a b y0 ym yc y1 t
    have hd : ∀ k, |d k| ≤ εv k := fun k => by
      exact defect_le_at (hdef k) hp ht
    exact en_mv_le_of Q hd hsq hη
  · -- The rate: from the table `Q S P`.
    intro t ht z hz
    set g := z - mv Q (y t) with hg
    have hPz : mv P z = y t + mv P g := by
      rw [hg, mv_sub, mv_mv hinv]; abel
    have tI : Interval.Mem t (Formula.toR ⟨a, b⟩) := ht
    have hyb : ∀ j, ((lowQ y0 ym yc y1 (rowAbs P j * R) j : ℚ) : ℝ) ≤ y t j ∧
        y t j ≤ ((highQ y0 ym yc y1 (rowAbs P j * R) j : ℚ) : ℝ) := fun j =>
      path_mem hab y0 ym yc y1 (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hR) ht j
    have hzb : ∀ j, ((lowQ y0 ym yc y1 (rowAbs P j * R) j : ℚ) : ℝ) ≤ mv P z j ∧
        mv P z j ≤ ((highQ y0 ym yc y1 (rowAbs P j * R) j : ℚ) : ℝ) := by
      intro j
      have h1 := path_mem hab y0 ym yc y1 (le_refl (0 : ℚ)) ht j
      have h2 := abs_le.1 ((abs_mv_le P g j).trans
        (mul_le_mul_of_nonneg_left hz (by exact_mod_cast
          (Finset.sum_nonneg fun _ _ => abs_nonneg _ : (0 : ℚ) ≤ rowAbs P j))))
      rw [hPz, Pi.add_apply]
      simp only [lowQ, highQ] at h1 ⊢
      push_cast at h1 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    choose σ hσ e using fun i => decomp (fs := fs) i (hsome i) hzb hyb tI hp
    have hσS : ∀ k l, Interval.Mem (σ k l)
        (Formula.toR (slopeTab fs (boxM P params a b y0 ym yc y1 R) k l)) := by
      intro k l
      obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 (hsome k l)
      simp only [slopeTab, hS, Option.getD_some]
      exact hσ k l S hS
    set A : Fin n → Fin n → ℝ := fun i j =>
      ∑ k, ∑ l, ((Q i k * P l j : ℚ) : ℝ) * σ k l with hA
    have hk : ∀ k, field fs p t (mv P z) k - field fs p t (y t) k = ∑ l, σ k l * mv P g l := by
      intro k
      rw [e k]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hPz, Pi.add_apply]
      ring
    have hdiff : ∀ i, F t z i - F t (mv Q (y t)) i = ∑ j, A i j * g j := by
      intro i
      have e1 : F t z i - F t (mv Q (y t)) i =
          ∑ k, (Q i k : ℝ) * (field fs p t (mv P z) k - field fs p t (y t) k) := by
        simp only [hF, mv_mv hinv]
        simp only [mv, ← Finset.sum_sub_distrib, mul_sub]
      rw [e1]
      simp only [hk, hA, mv, Finset.mul_sum, Finset.sum_mul]
      conv_lhs => enter [2, k]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      push_cast; ring
    have hq := quad_le (A := A) (fun i j => prod_mem Q P hσS i j) hrate g
    rw [ODE.en_sq]
    calc ∑ i, (z i - mv Q (y t) i) * (F t z i - F t (mv Q (y t)) i)
        = ∑ i, g i * ∑ j, A i j * g j := Finset.sum_congr rfl fun i _ => by rw [hdiff i]; rfl
      _ ≤ K * ∑ i, g i ^ 2 := hq

/-! ### Trajectories, with coordinates that may change between steps -/

/-- The matrix that turns old coordinates into new ones: `C = Q' P`. -/
def change (P Q' : Fin n → Fin n → ℚ) (r j : Fin n) : ℚ := ∑ k, Q' r k * P k j

/-- The checker's `changeQ` (over `ℚ`, in `Defs`) is `change`. -/
theorem changeQ_eq (P Q' : Fin n → Fin n → ℚ) (r j : Fin n) :
    changeQ P Q' r j = change P Q' r j := by simp only [changeQ, change, Fin.sum_ofFn]

lemma mv_change (P Q' : Fin n → Fin n → ℚ) (z : Fin n → ℝ) :
    mv (change P Q') z = mv Q' (mv P z) := by
  funext r
  simp only [mv, change]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- `Cᵀ C`: how `C` stretches lengths (`|C w|² = wᵀ (Cᵀ C) w`). -/
def gram (C : Fin n → Fin n → ℚ) (i j : Fin n) : ℚ := ∑ r, C r i * C r j

/-- The checker's `gramQ` (over `ℚ`, in `Defs`) is `gram`. -/
theorem gramQ_eq (C : Fin n → Fin n → ℚ) (i j : Fin n) :
    gramQ C i j = gram C i j := by simp only [gramQ, gram, Fin.sum_ofFn]

/-- The check where the coordinates change, after a step: the error `f`, a length in the old
coordinates `(P, Q)`, becomes at most `e` in the new ones `(P', Q')`. One of three ways:
nothing changes and `f ≤ e`; or each state value is within `rowAbs P j · f` and Pythagoras in the
new coordinates gives at most `e`; or `C = Q' P` stretches lengths by at most the row bound of
`Cᵀ C` (good when the coordinates change only a little). -/
def NodeOk (P Q P' Q' : Fin n → Fin n → ℚ) (f e : ℚ) : Prop :=
  (P' = P ∧ Q' = Q ∧ f ≤ e) ∨
    (0 ≤ e ∧ ∑ r, defIn Q' (fun j => rowAbs P j * f) r ^ 2 ≤ e ^ 2) ∨
    (0 ≤ e ∧ ∀ i, rateOf (gram (change P Q')) (gram (change P Q')) i * f ^ 2 ≤ e ^ 2)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `NodeOkQ` (over `ℚ`, in `Defs`) is `NodeOk`. -/
theorem NodeOkQ_eq (P Q P' Q' : Fin n → Fin n → ℚ) (f e : ℚ) :
    NodeOkQ P Q P' Q' f e = NodeOk P Q P' Q' f e := by
  simp only [NodeOkQ, NodeOk, (by ext; simp only [rateOfQ_eq] : @rateOfQ = @rateOf),
      (by ext; simp only [defInQ_eq] : @defInQ = @defIn),
      (by ext; simp only [changeQ_eq] : @changeQ = @change),
      (by ext; simp only [gramQ_eq] : @gramQ = @gram),
      (by ext; simp only [Englib.ODECoord.rowAbsQ_eq] : @Englib.ODECoord.rowAbsQ =
        @Englib.ODECoord.rowAbs), Fin.sum_ofFn]

instance (P Q P' Q' : Fin n → Fin n → ℚ) (f e : ℚ) : Decidable (NodeOk P Q P' Q' f e) := by
  unfold NodeOk; infer_instance

/-- **What the change check gives**: a true state within `f` of `y` in the old coordinates is
within `e` of it in the new ones. -/
lemma node_le {P Q P' Q' : Fin n → Fin n → ℚ} (hinv : IsInv P Q) {f e : ℚ}
    (h : NodeOk P Q P' Q' f e) {v y : Fin n → ℝ} (hv : ODE.en (mv Q v - mv Q y) ≤ f) :
    ODE.en (mv Q' v - mv Q' y) ≤ e := by
  rcases h with ⟨rfl, rfl, hfe⟩ | ⟨he, hsq⟩ | ⟨he, hg⟩
  · exact hv.trans (by exact_mod_cast hfe)
  swap
  · -- Through `C = Q' P`.
    set w := mv Q v - mv Q y with hw
    have hC : mv Q' v - mv Q' y = mv (change P Q') w := by
      rw [mv_change, hw, ← mv_sub, ← mv_sub, mv_mv hinv]
    rw [hC]
    have hf : 0 ≤ (f : ℝ) := (ODE.en_nonneg _).trans hv
    have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
    -- `|C w|² = wᵀ G w ≤ μ |w|²` with `μ = e² / f²`.
    rcases hf.eq_or_lt with hf0 | hfp
    · have : ODE.en w = 0 := le_antisymm (hf0 ▸ hv) (ODE.en_nonneg _)
      have hw0 : w = 0 := by
        have h2 := ODE.en_sq w
        rw [this] at h2
        funext k
        have h2' : ∑ i, w i ^ 2 = 0 := by rw [← h2]; ring
        have := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i)) |>.1 h2' k
          (Finset.mem_univ _)
        simpa using this
      have : mv (change P Q') w = 0 := by funext r; simp [mv, hw0]
      rw [this]
      simpa [ODE.en] using he'
    · have hfq : (0 : ℚ) < f := by exact_mod_cast hfp
      have hμ : ∀ i, rateOf (gram (change P Q')) (gram (change P Q')) i ≤ e ^ 2 / f ^ 2 :=
        fun i => (le_div_iff₀ (by positivity)).2 (hg i)
      have hq := quad_le (A := fun i j => ((gram (change P Q') i j : ℚ) : ℝ))
        (fun i j => ⟨le_rfl, le_rfl⟩) hμ w
      have hsq : ODE.en (mv (change P Q') w) ^ 2 =
          ∑ i, w i * ∑ j, ((gram (change P Q') i j : ℚ) : ℝ) * w j := by
        rw [ODE.en_sq]
        simp only [mv, gram]
        push_cast
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
        ring
      have h3 : ODE.en (mv (change P Q') w) ^ 2 ≤ (e : ℝ) ^ 2 := by
        rw [hsq]
        refine hq.trans ?_
        rw [← ODE.en_sq]
        have hv2 : ODE.en w ^ 2 ≤ (f : ℝ) ^ 2 := pow_le_pow_left₀ (ODE.en_nonneg _) hv 2
        have : ((e ^ 2 / f ^ 2 : ℚ) : ℝ) * ODE.en w ^ 2 ≤ ((e ^ 2 / f ^ 2 : ℚ) : ℝ) * f ^ 2 :=
          mul_le_mul_of_nonneg_left hv2 (by positivity)
        refine this.trans (le_of_eq ?_)
        push_cast
        field_simp
      nlinarith [ODE.en_nonneg (mv (change P Q') w)]
  · rw [← mv_sub]
    refine en_mv_le_of Q' (fun j => ?_) hsq he
    have e1 : (v - y) j = mv P (mv Q v - mv Q y) j := by rw [← mv_sub, mv_mv hinv]
    rw [e1]
    refine (abs_mv_le P _ j).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hv (by exact_mod_cast
      (Finset.sum_nonneg fun _ _ => abs_nonneg _ : (0 : ℚ) ≤ rowAbs P j))

/-- A trajectory checked in new coordinates with slope tables. Step `i` uses coordinates
`(P i, Q i)` with `P i · Q i = I`; it starts with error `E i` and ends with error `F i` (lengths in
its coordinates). The start error `δ` of the state becomes `allAbs (Q 0) · δ ≤ E 0`, and where the
coordinates change, `NodeOk` carries the error over. -/
def TrajOkM (fs : Fin n → Formula) (P Q : ℕ → Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (N : ℕ) (T : ℕ → ℚ) (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ) (E F : ℕ → ℚ)
    (Eps : ℕ → Fin n → ℚ)
    (Eta Ks : ℕ → ℚ) (R : ℚ) : Prop :=
  allAbs (Q 0) * δ ≤ E 0 ∧
    ∀ i < N, IsInv (P i) (Q i) ∧
      StepOkM fs (P i) (Q i) params (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) (Dp i)
        (E i) (Eps i)
        (Eta i) (Ks i) R (F i) ∧
      (i + 1 < N → NodeOk (P i) (Q i) (P (i + 1)) (Q (i + 1)) (F i) (E (i + 1)))

/-- The checker's `TrajOkMQ` (over `ℚ`, in `Defs`) is `TrajOkM`. -/
theorem TrajOkMQ_eq (fs : Fin n → Formula) (P Q : ℕ → Fin n → Fin n → ℚ)
    (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ) (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ)
    (E F : ℕ → ℚ) (Eps : ℕ → Fin n → ℚ) (Eta Ks : ℕ → ℚ) (R : ℚ) :
    TrajOkMQ fs P Q params N T Y M C Dp δ E F Eps Eta Ks R =
      TrajOkM fs P Q params N T Y M C Dp δ E F Eps Eta Ks R := by
  simp only [TrajOkMQ, TrajOkM, StepOkMQ_eq, NodeOkQ_eq, Englib.ODECoord.IsInvQ_eq,
      Englib.ODECoord.allAbsQ_eq]

instance (fs : Fin n → Formula) (P Q : ℕ → Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (N : ℕ) (T : ℕ → ℚ) (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ) (E F : ℕ → ℚ)
    (Eps : ℕ → Fin n → ℚ)
    (Eta Ks : ℕ → ℚ) (R : ℚ) :
    Decidable (TrajOkM fs P Q params N T Y M C Dp δ E F Eps Eta Ks R) := by
  unfold TrajOkM; infer_instance

/-- The limit check: on step `i`, value `j` widened by `rowAbs (P i) j · max (E i) (F i)` stays
within its limits (where given). -/
def LimitsOkM (P : ℕ → Fin n → Fin n → ℚ) (N : ℕ) (Y M C : ℕ → Fin n → ℚ) (E F : ℕ → ℚ)
    (low high : Fin n → Option ℚ) : Prop :=
  ∀ i < N, ∀ j : Fin n,
    (∀ l ∈ low j, l ≤ lowQ (Y i) (M i) (C i) (Y (i + 1)) (rowAbs (P i) j * max (E i) (F i)) j) ∧
    (∀ u ∈ high j, highQ (Y i) (M i) (C i) (Y (i + 1)) (rowAbs (P i) j * max (E i) (F i)) j ≤ u)

/-- The checker's `LimitsOkMQ` (over `ℚ`, in `Defs`) is `LimitsOkM`. -/
theorem LimitsOkMQ_eq (P : ℕ → Fin n → Fin n → ℚ) (N : ℕ) (Y M C : ℕ → Fin n → ℚ) (E F : ℕ → ℚ)
    (low high : Fin n → Option ℚ) :
    LimitsOkMQ P N Y M C E F low high = LimitsOkM P N Y M C E F low high := by
  simp only [LimitsOkMQ, LimitsOkM, Englib.ODEPath.lowQQ_eq, Englib.ODEPath.highQQ_eq,
      Englib.ODECoord.rowAbsQ_eq]

/-- **Every true solution that starts within `δ` of the first state (in every value) stays within
the limits at every time from `T 0` to `T N`.** -/
theorem within_limitsM {fs : Fin n → Formula} {P Q : ℕ → Fin n → Fin n → ℚ}
    {params : Array (Interval ℚ)} {N : ℕ} (hN : 0 < N) {T : ℕ → ℚ} {Y M C : ℕ → Fin n → ℚ}
    {Dp : ℕ → ℕ} {δ : ℚ} {E F : ℕ → ℚ} {Eps : ℕ → Fin n → ℚ} {Eta Ks : ℕ → ℚ} {R : ℚ}
    {low high : Fin n → Option ℚ} (h : TrajOkM fs P Q params N T Y M C Dp δ E F Eps Eta Ks R)
    (hl : LimitsOkM P N Y M C E F low high)
    {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (T 0 : ℝ) (T N)))
    (hx : ∀ t ∈ Ico (T 0 : ℝ) (T N), HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x (T 0) - toRv (Y 0)‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc (T 0 : ℝ) (T N)) (j : Fin n) :
    (∀ l ∈ low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ high j, x t j ≤ u) := by
  obtain ⟨hE0, hs⟩ := h
  have hT : ∀ i < N, T i < T (i + 1) := fun i hi => (hs i hi).2.1.1
  have hmono := times_mono hT
  have hw0 : ODE.en (mv (Q 0) (x (T 0)) - mv (Q 0) (toRv (Y 0))) ≤ E 0 := by
    rw [← mv_sub]
    refine (en_mv_le (Q 0) (ε := δ) fun k => ?_).trans (by exact_mod_cast hE0)
    have := norm_le_pi_norm (x (T 0) - toRv (Y 0)) k
    rw [Real.norm_eq_abs] at this
    exact this.trans h0
  have hsub : ∀ i < N, Icc (T i : ℝ) (T (i + 1)) ⊆ Icc (T 0 : ℝ) (T N) := by
    intro i hi
    apply Icc_subset_Icc
    · exact_mod_cast hmono 0 i (by omega) (by omega)
    · exact_mod_cast hmono (i + 1) N (by omega) le_rfl
  have stepAt : ∀ i < N, ODE.en (mv (Q i) (x (T i)) - mv (Q i) (toRv (Y i))) ≤ E i →
      (∀ t ∈ Icc (T i : ℝ) (T (i + 1)),
        ODE.en (mv (Q i) (x t) -
          mv (Q i) (path (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) t)) ≤
          max (E i) (F i)) ∧
      ODE.en (mv (Q i) (x (T (i + 1))) - mv (Q i) (toRv (Y (i + 1)))) ≤ F i :=
    fun i hi hstart =>
    step_boundM (hs i hi).1 (hs i hi).2.1 hp (hc.mono (hsub i hi))
      (fun t ht => hx t ⟨(hsub i hi ⟨ht.1, ht.2.le⟩).1, lt_of_lt_of_le ht.2
        (hsub i hi ⟨ht.1.trans ht.2.le, le_rfl⟩).2⟩) hstart
  have node : ∀ i < N, ODE.en (mv (Q i) (x (T i)) - mv (Q i) (toRv (Y i))) ≤ E i := by
    intro i
    induction i with
    | zero => intro _; exact hw0
    | succ i ih =>
      intro hi
      have hend := (stepAt i (by omega) (ih (by omega))).2
      exact node_le (hs i (by omega)).1 ((hs i (by omega)).2.2 hi) hend
  obtain ⟨i, hi, hti⟩ := cover N hN hT ht.1 ht.2
  have hb := (stepAt i hi (node i hi)).1 t hti
  -- Back in the state: `x = P (Q x)`.
  set y := path (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) t
  have e2 : x t j - y j = mv (P i) (mv (Q i) (x t) - mv (Q i) y) j := by
    rw [← mv_sub, mv_mv (hs i hi).1]; rfl
  have hv : |x t j - y j| ≤ ((rowAbs (P i) j * max (E i) (F i) : ℚ) : ℝ) := by
    rw [e2]
    refine (abs_mv_le (P i) _ j).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by exact_mod_cast
      (Finset.sum_nonneg fun _ _ => abs_nonneg _ : (0 : ℚ) ≤ rowAbs (P i) j))
  have hm := path_mem (hT i hi) (Y i) (M i) (C i) (Y (i + 1)) (le_rfl : (0 : ℚ) ≤ 0) hti j
  have hv' := abs_le.1 hv
  obtain ⟨hl1, hl2⟩ := hl i hi j
  simp only [lowQ, highQ] at hm hl1 hl2
  push_cast at hm hv'
  constructor
  · intro l hlj
    have c : (l : ℝ) ≤ ((min (Y i j) (Y (i + 1) j) - max (bend (Y i) (M i) (Y (i + 1)) j) 0 / 4 -
        cubMax * |C i j| - rowAbs (P i) j * max (E i) (F i) : ℚ) : ℝ) := by
      exact_mod_cast hl1 l hlj
    push_cast at c
    linarith [hm.1]
  · intro u huj
    have c : ((max (Y i j) (Y (i + 1) j) + max (-bend (Y i) (M i) (Y (i + 1)) j) 0 / 4 +
        cubMax * |C i j| + rowAbs (P i) j * max (E i) (F i) : ℚ) : ℝ) ≤ u := by
      exact_mod_cast hl2 u huj
    push_cast at c
    linarith [hm.2]

end ODEMatrix

end Englib
