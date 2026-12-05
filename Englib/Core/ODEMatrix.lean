/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.ODEPath

/-!
# Trajectories in new coordinates, checked with slope tables

`Englib.Core.ODECoord` checks a system in new coordinates `w = Q x` by rewriting every equation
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

open Set

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : ℕ}

/-! ### Ranges of products -/

/-- The lowest value of `c σ` for `σ` in `S`. -/
def termLo (c : ℚ) (S : Interval ℚ) : ℚ := min (c * S.lo) (c * S.hi)

/-- The highest value of `c σ` for `σ` in `S`. -/
def termHi (c : ℚ) (S : Interval ℚ) : ℚ := max (c * S.lo) (c * S.hi)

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

/-- Low end of entry `(i, j)` of `Q S P`. -/
def prodLo (Q : Fin n → Fin n → ℚ) (S : Fin n → Fin n → Interval ℚ) (P : Fin n → Fin n → ℚ)
    (i j : Fin n) : ℚ :=
  ∑ k, ∑ l, termLo (Q i k * P l j) (S k l)

/-- High end of entry `(i, j)` of `Q S P`. -/
def prodHi (Q : Fin n → Fin n → ℚ) (S : Fin n → Fin n → Interval ℚ) (P : Fin n → Fin n → ℚ)
    (i j : Fin n) : ℚ :=
  ∑ k, ∑ l, termHi (Q i k * P l j) (S k l)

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

lemma push_comm (lo hi : Fin n → Fin n → ℚ) (i j : Fin n) : push lo hi i j = push lo hi j i := by
  unfold push
  by_cases h : j = i
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false, add_comm (lo i j), add_comm (hi i j)]

/-- How fast value `i` can move away: the high end of `A i i` plus half the pushes. -/
def rateOf (lo hi : Fin n → Fin n → ℚ) (i : Fin n) : ℚ := hi i i + (∑ j, push lo hi i j) / 2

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

/-- The box of a step: the parabola, widened in value `j` by `rowAbs P j · R` (a length `R` in the
new coordinates moves value `j` by at most that much). -/
def boxM (P : Fin n → Fin n → ℚ) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym y1 : Fin n → ℚ) (R : ℚ) : Array (Interval ℚ) :=
  box n (fun j => lowQ y0 ym y1 (rowAbs P j * R) j) (fun j => highQ y0 ym y1 (rowAbs P j * R) j)
    ⟨a, b⟩ params

/-- The rate in the new coordinates: from the table `Q S P` of the slope table `S` on the box. -/
def rateM (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ)) (i : Fin n) :
    ℚ :=
  rateOf (prodLo Q (slopeTab fs bx) P) (prodHi Q (slopeTab fs bx) P) i

/-- The rate check: every slope range exists and every `rateM` is at most `μ`. -/
def RateOkM (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (bx : Array (Interval ℚ)) (μ : ℚ) :
    Prop :=
  (∀ i j : Fin n, (Formula.slope bx j (fs i)).isSome) ∧ ∀ i, rateM fs P Q bx i ≤ μ

/-- A table stored as an array of rows, so that each entry is computed once. -/
def tabA {α : Type} (f : Fin n → Fin n → α) : Array (Array α) :=
  Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => f i j

/-- Entry `(i, j)` of a stored table (`d` outside it). -/
def look {α : Type} (d : α) (A : Array (Array α)) (i j : Fin n) : α := (A.getD i #[]).getD j d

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

/-- Entry `i` of the defect in the new coordinates is at most `∑ₖ |Q i k| εₖ`, when the defect
of equation `k` is at most `εₖ`. -/
def defIn (Q : Fin n → Fin n → ℚ) (εv : Fin n → ℚ) (i : Fin n) : ℚ := ∑ k, |Q i k| * εv k

/-- The checks of one step in new coordinates: start error `δ > 0` and end error `e` (as lengths in
the new coordinates); defect `εv k` of each equation `k`, and `η`, their length in the new
coordinates (by Pythagoras: `η² ≥ ∑ᵢ defIn²`); rate `K`; radius `R`. -/
def StepOkM (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (a b : ℚ) (y0 ym y1 : Fin n → ℚ) (δ : ℚ) (εv : Fin n → ℚ) (η K R e : ℚ) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ η ∧ (∀ k, DefectAtQ (defF fs a b y0 ym y1 k) n a b params (εv k)) ∧
    ∑ i, defIn Q εv i ^ 2 ≤ η ^ 2 ∧ RateOkM fs P Q (boxM P params a b y0 ym y1 R) K ∧
    gbUp δ K η (b - a) ≤ e ∧ δ < R ∧ e < R

instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (a b : ℚ) (y0 ym y1 : Fin n → ℚ) (δ : ℚ) (εv : Fin n → ℚ) (η K R e : ℚ) :
    Decidable (StepOkM fs P Q params a b y0 ym y1 δ εv η K R e) := by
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

/-- **On a checked step, every true solution that starts within `δ` (a length in the new
coordinates) stays within `max δ e` of the parabola, and ends within `e` of the last state.** -/
theorem step_boundM {fs : Fin n → Formula} {P Q : Fin n → Fin n → ℚ} (hinv : IsInv P Q)
    {params : Array (Interval ℚ)} {a b : ℚ} {y0 ym y1 : Fin n → ℚ} {δ : ℚ} {εv : Fin n → ℚ}
    {η K R e : ℚ} (h : StepOkM fs P Q params a b y0 ym y1 δ εv η K R e)
    {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (a : ℝ) b))
    (hx : ∀ t ∈ Ico (a : ℝ) b, HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ODE.en (mv Q (x a) - mv Q (toRv y0)) ≤ δ) :
    (∀ t ∈ Icc (a : ℝ) b,
      ODE.en (mv Q (x t) - mv Q (path a b y0 ym y1 t)) ≤ max δ e) ∧
      ODE.en (mv Q (x b) - mv Q (toRv y1)) ≤ e := by
  obtain ⟨hab, hδ, hη, hdef, hsq, ⟨hsome, hrate⟩, hgb, hδR, heR⟩ := h
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hR : (0 : ℚ) ≤ R := by linarith
  set y := path a b y0 ym y1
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
    (y := fun t => mv Q (y t)) (y' := fun t => mv Q (path' a b y0 ym y1 t)) (δ := δ) (μ := K)
    (ε := (η : ℝ)) (R := R) (R' := max (δ : ℝ) e) hab'
    (continuous_mv Q (continuous_path a b y0 ym y1)).continuousOn
    (fun t _ => hasDerivWithinAt_mv Q (hasDerivAt_path hab y0 ym y1 t).hasDerivWithinAt)
    (by exact_mod_cast hδ) (by exact_mod_cast hη) ?_ ?_ hmax hmR (continuousOn_mv Q hc)
    (fun t ht => by
      have := hasDerivWithinAt_mv Q (hx t ht)
      simpa only [hF, mv_mv hinv] using this)
    (by simpa only [y, path_start] using h0)
  · refine ⟨fun t ht => (key t ht).trans (hmax t ht) |>.trans (by simp), ?_⟩
    have := (key b ⟨hab', le_rfl⟩).trans hgb'
    simpa only [y, path_end hab] using this
  · -- The defect: `Q` times the miss of the parabola.
    intro t ht
    have e1 : F t (mv Q (y t)) - mv Q (path' a b y0 ym y1 t) =
        mv Q (field fs p t (y t) - path' a b y0 ym y1 t) := by
      simp only [hF, mv_mv hinv, mv_sub]
    rw [e1]
    set d := field fs p t (y t) - path' a b y0 ym y1 t
    have hd : ∀ k, |d k| ≤ εv k := fun k => by
      exact defect_le_at (hdef k) hp ht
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
  · -- The rate: from the table `Q S P`.
    intro t ht z hz
    set g := z - mv Q (y t) with hg
    have hPz : mv P z = y t + mv P g := by
      rw [hg, mv_sub, mv_mv hinv]; abel
    have tI : Interval.Mem t (Formula.toR ⟨a, b⟩) := ht
    have hyb : ∀ j, ((lowQ y0 ym y1 (rowAbs P j * R) j : ℚ) : ℝ) ≤ y t j ∧
        y t j ≤ ((highQ y0 ym y1 (rowAbs P j * R) j : ℚ) : ℝ) := fun j =>
      path_mem hab y0 ym y1 (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hR) ht j
    have hzb : ∀ j, ((lowQ y0 ym y1 (rowAbs P j * R) j : ℚ) : ℝ) ≤ mv P z j ∧
        mv P z j ≤ ((highQ y0 ym y1 (rowAbs P j * R) j : ℚ) : ℝ) := by
      intro j
      have h1 := path_mem hab y0 ym y1 (le_refl (0 : ℚ)) ht j
      have h2 := abs_le.1 ((abs_mv_le P g j).trans
        (mul_le_mul_of_nonneg_left hz (by exact_mod_cast
          (Finset.sum_nonneg fun _ _ => abs_nonneg _ : (0 : ℚ) ≤ rowAbs P j))))
      rw [hPz, Pi.add_apply]
      simp only [lowQ, highQ] at h1 ⊢
      push_cast at h1 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    choose σ hσ e using fun i => decomp (fs := fs) i (hsome i) hzb hyb tI hp
    have hσS : ∀ k l, Interval.Mem (σ k l)
        (Formula.toR (slopeTab fs (boxM P params a b y0 ym y1 R) k l)) := by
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

/-! ### Trajectories -/

/-- A trajectory checked in new coordinates with slope tables: `P Q = I`, the start error `δ` of
the state becomes `allAbs Q · δ ≤ E 0`, and every step passes `StepOkM`. -/
def TrajOkM (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (N : ℕ) (T : ℕ → ℚ) (Y M : ℕ → Fin n → ℚ) (δ : ℚ) (E : ℕ → ℚ) (Eps : ℕ → Fin n → ℚ)
    (Eta Ks : ℕ → ℚ) (R : ℚ) : Prop :=
  IsInv P Q ∧ allAbs Q * δ ≤ E 0 ∧
    ∀ i < N, StepOkM fs P Q params (T i) (T (i + 1)) (Y i) (M i) (Y (i + 1)) (E i) (Eps i)
      (Eta i) (Ks i) R (E (i + 1))

instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (N : ℕ) (T : ℕ → ℚ) (Y M : ℕ → Fin n → ℚ) (δ : ℚ) (E : ℕ → ℚ) (Eps : ℕ → Fin n → ℚ)
    (Eta Ks : ℕ → ℚ) (R : ℚ) :
    Decidable (TrajOkM fs P Q params N T Y M δ E Eps Eta Ks R) := by
  unfold TrajOkM; infer_instance

/-- **Every true solution that starts within `δ` of the first state (in every value) stays within
the limits at every time from `T 0` to `T N`.** -/
theorem within_limitsM {fs : Fin n → Formula} {P Q : Fin n → Fin n → ℚ}
    {params : Array (Interval ℚ)} {N : ℕ} (hN : 0 < N) {T : ℕ → ℚ} {Y M : ℕ → Fin n → ℚ}
    {δ : ℚ} {E : ℕ → ℚ} {Eps : ℕ → Fin n → ℚ} {Eta Ks : ℕ → ℚ} {R : ℚ}
    {low high : Fin n → Option ℚ} (h : TrajOkM fs P Q params N T Y M δ E Eps Eta Ks R)
    (hl : LimitsOkQ (rowAbs P) N Y M E low high)
    {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (T 0 : ℝ) (T N)))
    (hx : ∀ t ∈ Ico (T 0 : ℝ) (T N), HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x (T 0) - toRv (Y 0)‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc (T 0 : ℝ) (T N)) (j : Fin n) :
    (∀ l ∈ low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ high j, x t j ≤ u) := by
  obtain ⟨hinv, hE0, hs⟩ := h
  have hT : ∀ i < N, T i < T (i + 1) := fun i hi => (hs i hi).1
  have hmono := times_mono hT
  have hw0 : ODE.en (mv Q (x (T 0)) - mv Q (toRv (Y 0))) ≤ E 0 := by
    rw [← mv_sub]
    refine (en_mv_le Q (ε := δ) fun k => ?_).trans (by exact_mod_cast hE0)
    have := norm_le_pi_norm (x (T 0) - toRv (Y 0)) k
    rw [Real.norm_eq_abs] at this
    exact this.trans h0
  have hsub : ∀ i < N, Icc (T i : ℝ) (T (i + 1)) ⊆ Icc (T 0 : ℝ) (T N) := by
    intro i hi
    apply Icc_subset_Icc
    · exact_mod_cast hmono 0 i (by omega) (by omega)
    · exact_mod_cast hmono (i + 1) N (by omega) le_rfl
  have stepAt : ∀ i < N, ODE.en (mv Q (x (T i)) - mv Q (toRv (Y i))) ≤ E i →
      (∀ t ∈ Icc (T i : ℝ) (T (i + 1)),
        ODE.en (mv Q (x t) - mv Q (path (T i) (T (i + 1)) (Y i) (M i) (Y (i + 1)) t)) ≤
          max (E i) (E (i + 1))) ∧
      ODE.en (mv Q (x (T (i + 1))) - mv Q (toRv (Y (i + 1)))) ≤ E (i + 1) := fun i hi hstart =>
    step_boundM hinv (hs i hi) hp (hc.mono (hsub i hi))
      (fun t ht => hx t ⟨(hsub i hi ⟨ht.1, ht.2.le⟩).1, lt_of_lt_of_le ht.2
        (hsub i hi ⟨ht.1.trans ht.2.le, le_rfl⟩).2⟩) hstart
  have node : ∀ i ≤ N, ODE.en (mv Q (x (T i)) - mv Q (toRv (Y i))) ≤ E i := by
    intro i
    induction i with
    | zero => intro _; exact hw0
    | succ i ih => intro hi; exact (stepAt i (by omega) (ih (by omega))).2
  obtain ⟨i, hi, hti⟩ := cover N hN hT ht.1 ht.2
  have hb := (stepAt i hi (node i hi.le)).1 t hti
  refine limits_of_near hl hi (hT i hi) hti j ?_
  -- Back in the state: `x = P (Q x)`.
  set y := path (T i) (T (i + 1)) (Y i) (M i) (Y (i + 1)) t
  have e2 : x t j - y j = mv P (mv Q (x t) - mv Q y) j := by
    rw [← mv_sub, mv_mv hinv]; rfl
  rw [e2]
  refine (abs_mv_le P _ j).trans ?_
  have hb' : ODE.en (mv Q (x t) - mv Q y) ≤ ((stepErr E i : ℚ) : ℝ) := by
    simpa only [stepErr, Rat.cast_max] using hb
  push_cast
  exact mul_le_mul_of_nonneg_left hb' (by exact_mod_cast
    (Finset.sum_nonneg fun _ _ => abs_nonneg _ : (0 : ℚ) ≤ rowAbs P j))

end ODEMatrix

end Englib
