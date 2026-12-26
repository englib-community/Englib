/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Slope.Defs
public import Englib.Core.NeuralNet.Graph
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Slopes of network graphs: monotonicity and Lipschitz bounds over a box

`Englib.Core.NeuralNet.Graph` bounds the outputs of a network over a box of inputs. This module
bounds how they change: for any two inputs `x`, `y` of the box, output `k` changes by

  `f_k(y) − f_k(x) = Σ_j s_j (y_j − x_j)`

for slopes `s_j` within intervals computed from the network (`outSlopes`). From them:
- **monotonicity**: if every `s_j` for input `j` is at least 0, output `k` does not decrease when
  input `j` increases and the others stay;
- **Lipschitz bounds**: `|f_k(y) − f_k(x)| ≤ Σ_j L_j |y_j − x_j|` with `L_j` the greatest
  `|s_j|`.

**The slopes** are difference quotients, not derivatives, so the ReLU's kink needs nothing
special. Each operation maps slope intervals to slope intervals:
- an affine map by the sign of each weight (`colLo`, `colHi`);
- a sum by adding them;
- a map entry by entry (ReLU, leaky ReLU, sigmoid, tanh) by multiplying them by the slopes of
  the map: for the ReLU 1 where the box is at least 0, 0 where it is at most 0, else `[0, 1]`
  (`reluT`); for the leaky ReLU of any slope `a` (also `a > 1` or `a < 0`) the same with `a`
  for 0 and the interval between `a` and 1 (`leakyT`); for the sigmoid `[0, 1/4]` and tanh
  `[0, 1]`, by the mean value theorem;
- a product by `x' y' − x y = y' (x' − x) + x (y' − y)`, with the boxes of `x` and `y`; a square,
  an exponential and a reciprocal by the slopes of these functions over the box, the sine and
  cosine by `[−1, 1]`;
- max pooling by the least and greatest over the group, as the change of a maximum lies between
  the changes of two members.
Softmax is not covered (`GOp.slope` gives `none`).

The slopes hold over the whole box, for any two inputs in it; they are not split into cells.

## Main definitions

* `NeuralNet.SlopeRow`: the change of one entry, with its slopes in given rows.

## Main statements

* `NeuralNet.gEval_slope`: **the change of every output between two inputs of the box is a sum
  of slopes within the computed rows times the changes of the inputs**.
* `NeuralNet.abs_sub_le_lipschitz`: the Lipschitz bound that follows.
* `NeuralNet.le_of_slope_nonneg`: the monotonicity that follows.
* `NeuralNet.sigR_slope`: `0 ≤ σ(b) − σ(a) ≤ (b − a) / 4` for `a ≤ b`.

## Tags

neural network, monotonicity, Lipschitz constant, slope, interval bound propagation

## Summary

- Contents: interval bounds on the slopes of network graphs
- Results: **monotonicity and Lipschitz bounds of a network over a box of inputs**
-/

@[expose] public section

noncomputable section

namespace Englib

namespace NeuralNet

open Finset

/-- The change `d` of one entry is `Σ_{j < n} s_j dx_j` for slopes `s_j` between the rows `lo`
and `hi` (read with 0 outside them). -/
def SlopeRow (lo hi : Array ℚ) (n : ℕ) (dx : ℕ → ℝ) (d : ℝ) : Prop :=
  ∃ s : ℕ → ℝ, (∀ j, ((at0 lo j : ℚ) : ℝ) ≤ s j ∧ s j ≤ ((at0 hi j : ℚ) : ℝ)) ∧
    d = ∑ j ∈ range n, s j * dx j

/-- Every entry of a node changes, between the runs `vx` and `vy`, as its slopes allow. -/
def SlopeOK (S : Slopes) (n : ℕ) (dx : ℕ → ℝ) (vx vy : Array ℝ) : Prop :=
  ∀ k, SlopeRow (rowOf S.1 k) (rowOf S.2 k) n dx (at0 vy k - at0 vx k)

/-! ### Helpers -/

lemma at0_empty {α : Type} [Zero α] (j : ℕ) : at0 (#[] : Array α) j = 0 := by simp [at0]

lemma slopeRow_zero (n : ℕ) (dx : ℕ → ℝ) : SlopeRow #[] #[] n dx 0 :=
  ⟨fun _ => 0, fun j => by simp [at0_empty], by simp⟩

lemma rowOf_rangeMap (m : ℕ) (f : ℕ → Array ℚ) (k : ℕ) :
    rowOf ((Array.range m).map f) k = if k < m then f k else #[] := by
  unfold rowOf
  rw [Array.getD_eq_getD_getElem?]
  by_cases h : k < m <;> simp [h]

lemma rowOf_map {α : Type} (f : α → Array ℚ) (a : Array α) (k : ℕ) :
    rowOf (a.map f) k = if h : k < a.size then f a[k] else #[] := by
  unfold rowOf
  rw [Array.getD_eq_getD_getElem?]
  by_cases h : k < a.size <;> simp [h]

lemma foldl_add_eq {α β : Type} [AddCommMonoid β] (f : α → β) :
    ∀ (l : List α) (a : β), l.foldl (fun s p => s + f p) a = a + (l.map f).sum
  | [], a => by simp
  | p :: l, a => by
    rw [List.foldl_cons, foldl_add_eq f l, List.map_cons, List.sum_cons, add_assoc]

lemma afold_eq {α β : Type} [AddCommMonoid β] (f : α → β) (row : Array α) :
    row.foldl (fun s p => s + f p) 0 = (row.toList.map f).sum := by
  rw [← Array.foldl_toList, foldl_add_eq, zero_add]

lemma list_sum_comm {α : Type} (l : List α) (n : ℕ) (g : α → ℕ → ℝ) :
    (l.map fun p => ∑ j ∈ range n, g p j).sum = ∑ j ∈ range n, (l.map fun p => g p j).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

/-- A slope between `c₀` and `c₁` from bounds on the change of `f` over ordered pairs. -/
lemma exists_slope (f : ℝ → ℝ) {c0 c1 : ℝ} (hc : c0 ≤ c1)
    (hf : ∀ a b, a ≤ b → c0 * (b - a) ≤ f b - f a ∧ f b - f a ≤ c1 * (b - a)) (a b : ℝ) :
    ∃ t, c0 ≤ t ∧ t ≤ c1 ∧ f b - f a = t * (b - a) := by
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨h1, h2⟩ := hf a b h.le
    have hp : 0 < b - a := by linarith
    refine ⟨(f b - f a) / (b - a), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; linarith
    · field_simp
  · subst h; exact ⟨c0, le_rfl, hc, by ring⟩
  · obtain ⟨h1, h2⟩ := hf b a h.le
    have hp : 0 < a - b := by linarith
    refine ⟨(f a - f b) / (a - b), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; linarith
    · field_simp; ring

/-! ### Slopes of the maps entry by entry -/

/-- The ReLU: a slope in `reluT lo hi` between two points of `[lo, hi]`. -/
lemma relu_slope {lo hi : ℚ} {a b : ℝ} (ha : (lo : ℝ) ≤ a ∧ a ≤ hi) (hb : (lo : ℝ) ≤ b ∧ b ≤ hi) :
    ∃ t : ℝ, ((reluT lo hi).1 : ℝ) ≤ t ∧ t ≤ (reluT lo hi).2 ∧
      max 0 b - max 0 a = t * (b - a) := by
  unfold reluT
  split_ifs with h1 h2
  · have h1' : (0 : ℝ) ≤ lo := by exact_mod_cast h1
    refine ⟨1, by simp, by simp, ?_⟩
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · have h2' : (hi : ℝ) ≤ 0 := by exact_mod_cast h2
    refine ⟨0, by simp, by simp, ?_⟩
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · obtain ⟨t, t1, t2, ht⟩ := exists_slope (max 0) zero_le_one (fun a b hab => by
      rcases le_total 0 a with h | h <;> rcases le_total 0 b with h' | h'
      · rw [max_eq_right h, max_eq_right h']; constructor <;> linarith
      · rw [max_eq_right h, max_eq_left h']; constructor <;> linarith
      · rw [max_eq_left h, max_eq_right h']; constructor <;> linarith
      · rw [max_eq_left h, max_eq_left h']; constructor <;> linarith) a b
    exact ⟨t, by simpa using t1, by simpa using t2, ht⟩

/-- The leaky ReLU of any slope `α` (also `α > 1` or `α < 0`): a slope in `leakyT α lo hi`
between two points of `[lo, hi]`, as each change is a mix of a change of slope 1 and one of
slope `α`. -/
lemma leaky_slope {α lo hi : ℚ} {a b : ℝ} (ha : (lo : ℝ) ≤ a ∧ a ≤ hi)
    (hb : (lo : ℝ) ≤ b ∧ b ≤ hi) :
    ∃ t : ℝ, ((leakyT α lo hi).1 : ℝ) ≤ t ∧ t ≤ (leakyT α lo hi).2 ∧
      leakyRR α b - leakyRR α a = t * (b - a) := by
  have hneg : ∀ x : ℝ, x ≤ 0 → leakyRR α x = α * x := by
    intro x hx
    unfold leakyRR
    split_ifs with h
    · have : x = 0 := le_antisymm hx h
      subst this; ring
    · rfl
  have hpos : ∀ x : ℝ, 0 ≤ x → leakyRR α x = x := by
    intro x hx; unfold leakyRR; simp [hx]
  unfold leakyT
  split_ifs with h1 h2
  · have h1' : (0 : ℝ) ≤ lo := by exact_mod_cast h1
    refine ⟨1, by simp, by simp, ?_⟩
    rw [hpos b (by linarith), hpos a (by linarith)]; ring
  · have h2' : (hi : ℝ) ≤ 0 := by exact_mod_cast h2
    refine ⟨α, le_rfl, le_rfl, ?_⟩
    rw [hneg b (by linarith), hneg a (by linarith)]; ring
  · have m1 : min (α : ℝ) 1 ≤ α := min_le_left _ _
    have m2 : min (α : ℝ) 1 ≤ 1 := min_le_right _ _
    have m3 : (α : ℝ) ≤ max (α : ℝ) 1 := le_max_left _ _
    have m4 : (1 : ℝ) ≤ max (α : ℝ) 1 := le_max_right _ _
    obtain ⟨t, t1, t2, ht⟩ := exists_slope (leakyRR α) (c0 := min (α : ℝ) 1)
      (c1 := max (α : ℝ) 1) (min_le_max) (fun a b hab => by
        rcases le_total 0 a with ha0 | ha0 <;> rcases le_total 0 b with hb0 | hb0
        · rw [hpos b hb0, hpos a ha0]
          constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 m2) (sub_nonneg.2 hab),
            mul_nonneg (sub_nonneg.2 m4) (sub_nonneg.2 hab)]
        · have : a = 0 := by linarith
          have : b = 0 := by linarith
          subst_vars; simp [hpos]
        · rw [hpos b hb0, hneg a ha0]
          constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 m2) hb0,
            mul_nonneg (sub_nonneg.2 m1) (neg_nonneg.2 ha0),
            mul_nonneg (sub_nonneg.2 m4) hb0, mul_nonneg (sub_nonneg.2 m3) (neg_nonneg.2 ha0)]
        · rw [hneg b hb0, hneg a ha0]
          constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 hab),
            mul_nonneg (sub_nonneg.2 m3) (sub_nonneg.2 hab)]) a b
    exact ⟨t, by push_cast; exact t1, by push_cast; exact t2, ht⟩

/-- The derivative of the sigmoid. -/
lemma hasDerivAt_sigR (x : ℝ) :
    HasDerivAt sigR (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
  have h1 : HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-x)) x := by
    have := ((hasDerivAt_neg x).exp).const_add 1
    simpa using this
  have h2 := h1.inv (by positivity)
  have e : sigR = (fun x => 1 + Real.exp (-x))⁻¹ := by
    funext y; simp [sigR]
  rw [e]
  convert h2 using 1
  ring

/-- **The sigmoid grows by at most a quarter of its argument**: `0 ≤ σ(b) − σ(a) ≤ (b − a)/4`
for `a ≤ b`. -/
theorem sigR_slope (a b : ℝ) (hab : a ≤ b) :
    0 * (b - a) ≤ sigR b - sigR a ∧ sigR b - sigR a ≤ (1 / 4) * (b - a) := by
  rcases hab.lt_or_eq with h | h
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope sigR
      (fun x => Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) h
      (fun x _ => (hasDerivAt_sigR x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_sigR x)
    have hp : 0 < b - a := by linarith
    have he := Real.exp_pos (-c)
    have hd0 : 0 ≤ Real.exp (-c) / (1 + Real.exp (-c)) ^ 2 := by positivity
    have hd1 : Real.exp (-c) / (1 + Real.exp (-c)) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 - Real.exp (-c))]
    have hq : sigR b - sigR a = Real.exp (-c) / (1 + Real.exp (-c)) ^ 2 * (b - a) := by
      rw [hc]; field_simp
    rw [hq]
    constructor <;> nlinarith
  · subst h; simp

/-- The sigmoid: a slope in `[0, 1/4]`. -/
lemma sig_slope (a b : ℝ) :
    ∃ t : ℝ, (((0 : ℚ), sigSlope).1 : ℝ) ≤ t ∧ t ≤ ((0 : ℚ), sigSlope).2 ∧
      sigR b - sigR a = t * (b - a) := by
  obtain ⟨t, t1, t2, ht⟩ := exists_slope sigR (by norm_num : (0 : ℝ) ≤ 1 / 4) sigR_slope a b
  exact ⟨t, by simpa using t1, by simpa [sigSlope] using t2, ht⟩

/-- tanh: a slope in `[0, 1]`. -/
lemma tanh_slope (a b : ℝ) :
    ∃ t : ℝ, (((0 : ℚ), (1 : ℚ)).1 : ℝ) ≤ t ∧ t ≤ ((0 : ℚ), (1 : ℚ)).2 ∧
      Real.tanh b - Real.tanh a = t * (b - a) := by
  obtain ⟨t, t1, t2, ht⟩ := exists_slope Real.tanh (by norm_num : (0 : ℝ) ≤ 1) (fun a b hab => by
    rw [tanh_eq, tanh_eq]
    have := sigR_slope (2 * a) (2 * b) (by linarith)
    constructor <;> linarith [this.1, this.2]) a b
  exact ⟨t, by simpa using t1, by simpa using t2, ht⟩

/-- A slope between `c₀` and `c₁` from bounds on one change `f₁ − f₀` over a step `d`. -/
lemma exists_slope_step {f0 f1 d c0 c1 : ℝ} (hc : c0 ≤ c1) (h0 : d = 0 → f1 = f0)
    (h1 : 0 ≤ (f1 - f0 - c0 * d) * d) (h2 : 0 ≤ (c1 * d - (f1 - f0)) * d) :
    ∃ t, c0 ≤ t ∧ t ≤ c1 ∧ f1 - f0 = t * d := by
  by_cases hd : d = 0
  · exact ⟨c0, le_rfl, hc, by rw [h0 hd, hd]; ring⟩
  · have hp : 0 < d * d := mul_self_pos.2 hd
    refine ⟨(f1 - f0) * d / (d * d), ?_, ?_, by field_simp⟩
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; linarith

/-- The slopes of the exponential over an interval. -/
lemma exp_slope {lo hi : ℚ} {a b : ℝ} (ha : (lo : ℝ) ≤ a ∧ a ≤ hi) (hb : (lo : ℝ) ≤ b ∧ b ≤ hi) :
    ∃ t : ℝ, (expDn lo : ℝ) ≤ t ∧ t ≤ (expUp hi : ℝ) ∧
      Real.exp b - Real.exp a = t * (b - a) := by
  -- `e^x (y − x) ≤ e^y − e^x` for every `x` and `y`
  have key : ∀ x y : ℝ, Real.exp x * (y - x) ≤ Real.exp y - Real.exp x := fun x y => by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x)) (Real.exp_pos x).le
    rw [← Real.exp_add, add_sub_cancel] at this
    linarith
  have hl : ∀ x : ℝ, (lo : ℝ) ≤ x → (expDn lo : ℝ) ≤ Real.exp x := fun x hx =>
    (expDn_le _).trans (Real.exp_le_exp.2 hx)
  have hu : ∀ x : ℝ, x ≤ hi → Real.exp x ≤ (expUp hi : ℝ) := fun x hx =>
    (Real.exp_le_exp.2 hx).trans (le_expUp _)
  have k1 := key a b
  have k2 := key b a
  refine exists_slope_step ((hl a ha.1).trans (hu a ha.2))
    (fun h => by rw [show b = a by linarith]) ?_ ?_
  · rcases le_total a b with h | h
    · exact mul_nonneg (by nlinarith [mul_le_mul_of_nonneg_right (hl a ha.1) (sub_nonneg.2 h)])
        (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (by nlinarith [mul_le_mul_of_nonneg_right (hl b hb.1) (sub_nonneg.2 h)]) (by linarith)
  · rcases le_total a b with h | h
    · exact mul_nonneg (by nlinarith [mul_le_mul_of_nonneg_right (hu b hb.2) (sub_nonneg.2 h)])
        (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (by nlinarith [mul_le_mul_of_nonneg_right (hu a ha.2) (sub_nonneg.2 h)]) (by linarith)

/-- The slopes of the square over an interval. -/
lemma square_slope {lo hi : ℚ} {a b : ℝ} (ha : (lo : ℝ) ≤ a ∧ a ≤ hi) (hb : (lo : ℝ) ≤ b ∧ b ≤ hi) :
    ∃ t : ℝ, ((2 * lo : ℚ) : ℝ) ≤ t ∧ t ≤ ((2 * hi : ℚ) : ℝ) ∧ b * b - a * a = t * (b - a) :=
  ⟨a + b, by push_cast; linarith [ha.1, hb.1], by push_cast; linarith [ha.2, hb.2], by ring⟩

/-- The slopes of the reciprocal over an interval that leaves out 0. -/
lemma recip_slope {lo hi : ℚ} (h0 : noZero lo hi = true) {a b : ℝ} (ha : (lo : ℝ) ≤ a ∧ a ≤ hi)
    (hb : (lo : ℝ) ≤ b ∧ b ≤ hi) :
    ∃ t : ℝ, ((recipT lo hi).1 : ℝ) ≤ t ∧ t ≤ ((recipT lo hi).2 : ℝ) ∧
      1 / b - 1 / a = t * (b - a) := by
  simp only [noZero, Bool.or_eq_true, decide_eq_true_eq] at h0
  unfold recipT
  split_ifs with h
  · have hl : (0 : ℝ) < lo := by exact_mod_cast h
    have a0 : 0 < a := hl.trans_le ha.1
    have b0 : 0 < b := hl.trans_le hb.1
    have hu : (0 : ℝ) < hi := a0.trans_le ha.2
    refine ⟨-1 / (a * b), ?_, ?_, by field_simp; ring⟩
    · push_cast
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul ha.1 hb.1 hl.le a0.le)
    · push_cast
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul ha.2 hb.2 b0.le hu.le)
  · have hh : (hi : ℝ) < 0 := by exact_mod_cast h0.resolve_left h
    have a0 : a < 0 := ha.2.trans_lt hh
    have b0 : b < 0 := hb.2.trans_lt hh
    have hl : (lo : ℝ) < 0 := ha.1.trans_lt a0
    refine ⟨-1 / (a * b), ?_, ?_, by field_simp [a0.ne, b0.ne]; ring⟩
    · push_cast
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (mul_pos_of_neg_of_neg hh hh) (by nlinarith [ha.2, hb.2])
    · push_cast
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (mul_pos_of_neg_of_neg a0 b0) (by nlinarith [ha.1, hb.1])

/-- The slopes of a function that changes at most as fast as its argument. -/
lemma lipschitz_slope {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ |x - y|) (a b : ℝ) :
    ∃ t : ℝ, ((-1 : ℚ) : ℝ) ≤ t ∧ t ≤ ((1 : ℚ) : ℝ) ∧ f b - f a = t * (b - a) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (hf b a)
  push_cast
  refine exists_slope_step (by norm_num) (fun h => by rw [show b = a by linarith]) ?_ ?_ <;>
    rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at h1 h2
    exact mul_nonneg (by linarith) (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at h1 h2
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at h1 h2
    exact mul_nonneg (by linarith) (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at h1 h2
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-! ### Each operation keeps the changes within its slopes -/

lemma list_sum_sub {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map fun p => f p - g p).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

/-- A map entry by entry whose slopes at entry `k` lie in `T k`. -/
lemma slope_scale {n m : ℕ} {T : ℕ → ℚ × ℚ} {S : Slopes} {dx : ℕ → ℝ}
    {vx vy wx wy : Array ℝ} (hS : SlopeOK S n dx vx vy)
    (hw : ∀ k, k < m → ∃ t : ℝ, ((T k).1 : ℝ) ≤ t ∧ t ≤ (T k).2 ∧
      at0 wy k - at0 wx k = t * (at0 vy k - at0 vx k))
    (hm : ∀ k, m ≤ k → at0 wy k - at0 wx k = 0) : SlopeOK (scaleS n m T S) n dx wx wy := by
  intro k
  unfold scaleS
  simp only [rowOf_rangeMap]
  by_cases hk : k < m
  · simp only [hk, ↓reduceIte]
    obtain ⟨s, hs, hd⟩ := hS k
    obtain ⟨t, t1, t2, he⟩ := hw k hk
    refine ⟨fun j => if j < n then t * s j else 0, fun j => ?_, ?_⟩
    · rw [at0_rangeMap, at0_rangeMap]
      by_cases hj : j < n
      · simp only [hj, ↓reduceIte]
        exact imul_mem t1 t2 (hs j).1 (hs j).2
      · simp [hj]
    · rw [he, hd, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_range.1 hj, ↓reduceIte]; ring
  · simp only [hk, ↓reduceIte]
    rw [hm k (by omega)]
    exact slopeRow_zero n dx

/-- A map entry by entry over the box of its input. -/
lemma slope_mapOp {n : ℕ} {f : ℝ → ℝ} {T : ℕ → ℚ × ℚ} {l u : Array ℚ} {S : Slopes}
    {dx : ℕ → ℝ} {vx vy : Array ℝ} (hbx : BoxA l u vx) (hby : BoxA l u vy)
    (hS : SlopeOK S n dx vx vy)
    (hT : ∀ k (a b : ℝ), ((at0 l k : ℚ) : ℝ) ≤ a ∧ a ≤ ((at0 u k : ℚ) : ℝ) →
      ((at0 l k : ℚ) : ℝ) ≤ b ∧ b ≤ ((at0 u k : ℚ) : ℝ) →
      ∃ t : ℝ, ((T k).1 : ℝ) ≤ t ∧ t ≤ (T k).2 ∧ f b - f a = t * (b - a)) :
    SlopeOK (scaleS n l.size T S) n dx (vx.map f) (vy.map f) := by
  refine slope_scale hS (fun k hk => ?_) (fun k hk => ?_)
  · rw [at0_map, at0_map]
    have h1 : k < vx.size := hbx.1 ▸ hk
    have h2 : k < vy.size := hby.1 ▸ hk
    simp only [h1, h2, ↓reduceIte]
    exact hT k _ _ (hbx.2.2 k) (hby.2.2 k)
  · rw [at0_map, at0_map]
    have h1 : ¬ k < vx.size := by rw [← hbx.1]; omega
    have h2 : ¬ k < vy.size := by rw [← hby.1]; omega
    simp [h1, h2]

/-- A sum of two nodes of `m` entries. -/
lemma slope_add {n m : ℕ} {A B : Slopes} {dx : ℕ → ℝ} {ax ay bx bY : Array ℝ}
    (hA : SlopeOK A n dx ax ay) (hB : SlopeOK B n dx bx bY) (h1 : ax.size = m)
    (h2 : ay.size = m) (h3 : bx.size = m) (h4 : bY.size = m) :
    SlopeOK ((Array.range m).map fun k => (Array.range n).map fun j =>
        at0 (rowOf A.1 k) j + at0 (rowOf B.1 k) j,
      (Array.range m).map fun k => (Array.range n).map fun j =>
        at0 (rowOf A.2 k) j + at0 (rowOf B.2 k) j) n dx
      (Array.zipWith (· + ·) ax bx) (Array.zipWith (· + ·) ay bY) := by
  intro k
  simp only [rowOf_rangeMap]
  rw [at0_zipWith', at0_zipWith']
  by_cases hk : k < m
  · simp only [hk, h1, h2, h3, h4, and_self, ↓reduceIte]
    obtain ⟨sa, hsa, hda⟩ := hA k
    obtain ⟨sb, hsb, hdb⟩ := hB k
    refine ⟨fun j => if j < n then sa j + sb j else 0, fun j => ?_, ?_⟩
    · rw [at0_rangeMap, at0_rangeMap]
      by_cases hj : j < n
      · simp only [hj, ↓reduceIte]; push_cast
        constructor <;> linarith [(hsa j).1, (hsa j).2, (hsb j).1, (hsb j).2]
      · simp [hj]
    · have : at0 ay k + at0 bY k - (at0 ax k + at0 bx k) =
          (at0 ay k - at0 ax k) + (at0 bY k - at0 bx k) := by ring
      rw [this, hda, hdb, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_range.1 hj, ↓reduceIte]; ring
  · simp only [hk, h1, h2, h3, h4, and_self, ↓reduceIte, sub_self]
    exact slopeRow_zero n dx

/-- An affine map with sparse rows, one bias per row. -/
lemma slope_affine {n : ℕ} (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ)
    (hrb : rows.size = b.size) {S : Slopes} {dx : ℕ → ℝ} {vx vy : Array ℝ}
    (hS : SlopeOK S n dx vx vy) :
    SlopeOK (rows.map fun row => (Array.range n).map (colLo row S),
        rows.map fun row => (Array.range n).map (colHi row S)) n dx
      (Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row vx) rows b)
      (Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row vy) rows b) := by
  intro k
  simp only [rowOf_map]
  rw [at0_zipWith, at0_zipWith]
  by_cases hk : k < rows.size
  · have hkb : k < b.size := hrb ▸ hk
    simp only [hk, hkb, and_self, dite_true]
    choose σ hσ hd using hS
    set row := rows[k]
    refine ⟨fun j => if j < n then (row.toList.map fun p => (p.2 : ℝ) * σ p.1 j).sum else 0,
      fun j => ?_, ?_⟩
    · rw [at0_rangeMap, at0_rangeMap]
      by_cases hj : j < n
      · simp only [hj, ↓reduceIte]
        unfold colLo colHi
        rw [afold_eq, afold_eq, Rat.cast_list_sum, Rat.cast_list_sum, List.map_map,
          List.map_map]
        constructor
        · apply List.sum_le_sum
          intro p _
          simp only [Function.comp]
          split_ifs with hw
          · have hw' : (0 : ℝ) ≤ p.2 := by exact_mod_cast hw
            push_cast; exact mul_le_mul_of_nonneg_left (hσ p.1 j).1 hw'
          · have hw' : (p.2 : ℝ) ≤ 0 := by push Not at hw; exact_mod_cast hw.le
            push_cast; exact mul_le_mul_of_nonpos_left (hσ p.1 j).2 hw'
        · apply List.sum_le_sum
          intro p _
          simp only [Function.comp]
          split_ifs with hw
          · have hw' : (0 : ℝ) ≤ p.2 := by exact_mod_cast hw
            push_cast; exact mul_le_mul_of_nonneg_left (hσ p.1 j).2 hw'
          · have hw' : (p.2 : ℝ) ≤ 0 := by push Not at hw; exact_mod_cast hw.le
            push_cast; exact mul_le_mul_of_nonpos_left (hσ p.1 j).1 hw'
      · simp [hj]
    · have e : (b[k] : ℝ) + sdotR row vy - ((b[k] : ℝ) + sdotR row vx) =
          sdotR row vy - sdotR row vx := by ring
      rw [e]
      unfold sdotR
      rw [afold_eq, afold_eq, list_sum_sub]
      have : (row.toList.map fun p => (p.2 : ℝ) * at0 vy p.1 - (p.2 : ℝ) * at0 vx p.1) =
          row.toList.map fun p => ∑ j ∈ range n, (p.2 : ℝ) * σ p.1 j * dx j := by
        apply List.map_congr_left
        intro p _
        rw [← mul_sub, hd p.1, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [this, list_sum_comm]
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_range.1 hj, ↓reduceIte]
      rw [List.sum_map_mul_right]
  · simp only [hk, false_and, dite_false, sub_self]
    exact slopeRow_zero n dx

/-- A fold of `max` from `a`: it is `a` or a member, and at least both. -/
lemma fold_max {β : Type} [LinearOrder β] (f : ℕ → β) :
    ∀ (is : List ℕ) (a : β), (is.foldl (fun m k => max m (f k)) a = a ∨
      ∃ j ∈ is, is.foldl (fun m k => max m (f k)) a = f j) ∧
      a ≤ is.foldl (fun m k => max m (f k)) a ∧
      ∀ j ∈ is, f j ≤ is.foldl (fun m k => max m (f k)) a
  | [], a => ⟨Or.inl rfl, le_rfl, by simp⟩
  | i :: is, a => by
    obtain ⟨h1, h2, h3⟩ := fold_max f is (max a (f i))
    simp only [List.foldl_cons]
    refine ⟨?_, le_trans (le_max_left _ _) h2, ?_⟩
    · rcases h1 with h | ⟨j, hj, h⟩
      · rcases le_total a (f i) with hai | hai
        · exact Or.inr ⟨i, by simp, by rw [h, max_eq_right hai]⟩
        · exact Or.inl (by rw [h, max_eq_left hai])
      · exact Or.inr ⟨j, by simp [hj], h⟩
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact le_trans (le_max_right _ _) h2
      · exact h3 j hj

/-- A fold of `min` from `a` is at most `a` and every member. -/
lemma fold_min {β : Type} [LinearOrder β] (f : ℕ → β) :
    ∀ (is : List ℕ) (a : β), is.foldl (fun m k => min m (f k)) a ≤ a ∧
      ∀ j ∈ is, is.foldl (fun m k => min m (f k)) a ≤ f j
  | [], a => ⟨le_rfl, by simp⟩
  | i :: is, a => by
    obtain ⟨h2, h3⟩ := fold_min f is (min a (f i))
    simp only [List.foldl_cons]
    refine ⟨le_trans h2 (min_le_left _ _), fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact le_trans h2 (min_le_right _ _)
    · exact h3 j hj

/-- The maximum over a nonempty group is a member and at least every member. -/
lemma gmaxR_spec (x : Array ℝ) {g : Array ℕ} (hg : 0 < g.size) :
    (∃ i ∈ g.toList, gmaxR x g = at0 x i) ∧ ∀ i ∈ g.toList, at0 x i ≤ gmaxR x g := by
  unfold gmaxR
  rcases hgl : g.toList with _ | ⟨i, is⟩
  · simp [← Array.length_toList, hgl] at hg
  · obtain ⟨h1, h2, h3⟩ := fold_max (fun k => at0 x k) is (at0 x i)
    refine ⟨?_, fun j hj => ?_⟩
    · rcases h1 with h | ⟨j, hj, h⟩
      · exact ⟨i, by simp, h⟩
      · exact ⟨j, by simp [hj], h⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact h2
      · exact h3 j hj

lemma gminCol_le (S : Array (Array ℚ)) (g : Array ℕ) (j : ℕ) :
    ∀ i ∈ g.toList, gminCol S g j ≤ at0 (rowOf S i) j := by
  unfold gminCol
  rcases g.toList with _ | ⟨i, is⟩
  · simp
  · obtain ⟨h2, h3⟩ := fold_min (fun k => at0 (rowOf S k) j) is (at0 (rowOf S i) j)
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h2
    · exact h3 k hk

lemma le_gmaxCol (S : Array (Array ℚ)) (g : Array ℕ) (j : ℕ) :
    ∀ i ∈ g.toList, at0 (rowOf S i) j ≤ gmaxCol S g j := by
  unfold gmaxCol
  rcases g.toList with _ | ⟨i, is⟩
  · simp
  · obtain ⟨_, h2, h3⟩ := fold_max (fun k => at0 (rowOf S k) j) is (at0 (rowOf S i) j)
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h2
    · exact h3 k hk

/-- Max pooling over nonempty groups. -/
lemma slope_maxpool {n : ℕ} (groups : Array (Array ℕ))
    (hg : ∀ i (h : i < groups.size), 0 < groups[i].size)
    {S : Slopes} {dx : ℕ → ℝ} {vx vy : Array ℝ} (hS : SlopeOK S n dx vx vy) :
    SlopeOK (groups.map fun g => (Array.range n).map (gminCol S.1 g),
        groups.map fun g => (Array.range n).map (gmaxCol S.2 g)) n dx
      (groups.map (gmaxR vx)) (groups.map (gmaxR vy)) := by
  intro k
  simp only [rowOf_map]
  rw [at0_map', at0_map']
  by_cases hk : k < groups.size
  · simp only [hk, dite_true]
    set g := groups[k]
    have hg0 : 0 < g.size := hg k hk
    choose σ hσ hd using hS
    obtain ⟨⟨ix, hix, ex⟩, -⟩ := gmaxR_spec vx hg0
    obtain ⟨⟨iy, hiy, ey⟩, -⟩ := gmaxR_spec vy hg0
    have lx := (gmaxR_spec vx hg0).2
    have ly := (gmaxR_spec vy hg0).2
    set A := at0 vy ix - at0 vx ix
    set B := at0 vy iy - at0 vx iy
    set D := gmaxR vy g - gmaxR vx g
    have hA : A ≤ D := by have := ly ix hix; simp only [A, D]; linarith
    have hB : D ≤ B := by have := lx iy hiy; simp only [B, D]; linarith
    obtain ⟨θ, θ0, θ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ D = θ * A + (1 - θ) * B := by
      rcases hA.lt_or_eq with h | h
      · have hp : 0 < B - A := by linarith
        refine ⟨(B - D) / (B - A), div_nonneg (by linarith) hp.le, ?_, ?_⟩
        · rw [div_le_one hp]; linarith
        · field_simp; ring
      · exact ⟨1, zero_le_one, le_rfl, by rw [← h]; ring⟩
    refine ⟨fun j => if j < n then θ * σ ix j + (1 - θ) * σ iy j else 0, fun j => ?_, ?_⟩
    · rw [at0_rangeMap, at0_rangeMap]
      by_cases hj : j < n
      · simp only [hj, ↓reduceIte]
        have m1 : ((gminCol S.1 g j : ℚ) : ℝ) ≤ σ ix j :=
          le_trans (by exact_mod_cast gminCol_le S.1 g j ix hix) (hσ ix j).1
        have m2 : ((gminCol S.1 g j : ℚ) : ℝ) ≤ σ iy j :=
          le_trans (by exact_mod_cast gminCol_le S.1 g j iy hiy) (hσ iy j).1
        have m3 : σ ix j ≤ ((gmaxCol S.2 g j : ℚ) : ℝ) :=
          le_trans (hσ ix j).2 (by exact_mod_cast le_gmaxCol S.2 g j ix hix)
        have m4 : σ iy j ≤ ((gmaxCol S.2 g j : ℚ) : ℝ) :=
          le_trans (hσ iy j).2 (by exact_mod_cast le_gmaxCol S.2 g j iy hiy)
        constructor <;> nlinarith [mul_nonneg θ0 (sub_nonneg.2 m1),
          mul_nonneg (sub_nonneg.2 θ1) (sub_nonneg.2 m2), mul_nonneg θ0 (sub_nonneg.2 m3),
          mul_nonneg (sub_nonneg.2 θ1) (sub_nonneg.2 m4)]
      · simp [hj]
    · rw [hθ, show A = at0 vy ix - at0 vx ix from rfl, show B = at0 vy iy - at0 vx iy from rfl,
        hd ix, hd iy, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_range.1 hj, ↓reduceIte]; ring
  · simp only [hk, dite_false, sub_self]
    exact slopeRow_zero n dx

/-- The slopes of a node depend only on how its entries change. -/
lemma SlopeOK.congr {S : Slopes} {n : ℕ} {dx : ℕ → ℝ} {vx vy wx wy : Array ℝ}
    (h : SlopeOK S n dx vx vy) (he : ∀ k, at0 wy k - at0 wx k = at0 vy k - at0 vx k) :
    SlopeOK S n dx wx wy := fun k => by rw [he k]; exact h k

/-- A product of two nodes: `x' y' − x y = y' (x' − x) + x (y' − y)`. -/
lemma slope_mul {n : ℕ} {A B : Slopes} {dx : ℕ → ℝ} {la ua lb ub : Array ℚ}
    {ax ay bx bY : Array ℝ} (hax : BoxA la ua ax) (hay : BoxA la ua ay) (hbx : BoxA lb ub bx)
    (hby : BoxA lb ub bY) (hA : SlopeOK A n dx ax ay) (hB : SlopeOK B n dx bx bY)
    (hs : la.size = lb.size) :
    SlopeOK ((Array.range (min la.size lb.size)).map fun k => (Array.range n).map fun j =>
        at0 (rowOf (scaleS n (min la.size lb.size) (fun k => (at0 lb k, at0 ub k)) A).1 k) j +
          at0 (rowOf (scaleS n (min la.size lb.size) (fun k => (at0 la k, at0 ua k)) B).1 k) j,
      (Array.range (min la.size lb.size)).map fun k => (Array.range n).map fun j =>
        at0 (rowOf (scaleS n (min la.size lb.size) (fun k => (at0 lb k, at0 ub k)) A).2 k) j +
          at0 (rowOf (scaleS n (min la.size lb.size) (fun k => (at0 la k, at0 ua k)) B).2 k) j)
      n dx (Array.zipWith (· * ·) ax bx) (Array.zipWith (· * ·) ay bY) := by
  have s1 := hax.1
  have s2 := hay.1
  have s3 := hbx.1
  have s4 := hby.1
  have h1 : SlopeOK (scaleS n (min la.size lb.size) (fun k => (at0 lb k, at0 ub k)) A) n dx
      (Array.zipWith (· * ·) ax bY) (Array.zipWith (· * ·) ay bY) := by
    refine slope_scale hA (fun k hk => ⟨at0 bY k, (hby.2.2 k).1, (hby.2.2 k).2, ?_⟩)
      (fun k hk => ?_) <;> rw [at0_zipWith', at0_zipWith']
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have h2 : SlopeOK (scaleS n (min la.size lb.size) (fun k => (at0 la k, at0 ua k)) B) n dx
      (Array.zipWith (· * ·) ax bx) (Array.zipWith (· * ·) ax bY) := by
    refine slope_scale hB (fun k hk => ⟨at0 ax k, (hax.2.2 k).1, (hax.2.2 k).2, ?_⟩)
      (fun k hk => ?_) <;> rw [at0_zipWith', at0_zipWith']
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  refine (slope_add h1 h2 (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega)).congr fun k => ?_
  simp only [at0_zipWith', Array.size_zipWith]
  by_cases hk : k < la.size
  · simp only [show k < ax.size by omega, show k < ay.size by omega, show k < bx.size by omega,
      show k < bY.size by omega, lt_min_iff, and_self, ite_true]
    ring
  · simp [show ¬ k < ax.size by omega, show ¬ k < ay.size by omega]

/-- **One operation**: if every node before it changes within its slopes, so does its
output. -/
theorem GOp.slope_mem (op : GOp) {n : ℕ} {dx : ℕ → ℝ} {vx vy : Array (Array ℝ)}
    {bs : Array (Array ℚ × Array ℚ)} {ss : Array Slopes} {S' : Slopes}
    (hbx : ∀ i, BoxA (nodeB bs i).1 (nodeB bs i).2 (node vx i))
    (hby : ∀ i, BoxA (nodeB bs i).1 (nodeB bs i).2 (node vy i))
    (hS : ∀ i, SlopeOK (nodeS ss i) n dx (node vx i) (node vy i)) (hok : op.ok bs = true)
    (hsl : op.slope n bs ss = some S') : SlopeOK S' n dx (op.evalR vx) (op.evalR vy) := by
  cases op with
  | affine s rows b =>
    simp only [GOp.slope] at hsl
    split_ifs at hsl with hrb
    simp only [Option.some.injEq] at hsl
    subst hsl
    exact slope_affine rows b hrb (hS s)
  | relu s =>
    rcases hp : nodeB bs s with ⟨l, u⟩
    simp only [GOp.slope, hp, Option.some.injEq] at hsl
    subst hsl
    have hx := hbx s; have hy := hby s
    rw [hp] at hx hy
    exact slope_mapOp hx hy (hS s) (fun k a b ha hb => relu_slope ha hb)
  | leaky s α =>
    rcases hp : nodeB bs s with ⟨l, u⟩
    simp only [GOp.slope, hp, Option.some.injEq] at hsl
    subst hsl
    have hx := hbx s; have hy := hby s
    rw [hp] at hx hy
    exact slope_mapOp hx hy (hS s) (fun k a b ha hb => leaky_slope ha hb)
  | add a b =>
    simp only [GOp.ok, beq_iff_eq] at hok
    simp only [GOp.slope, Option.some.injEq] at hsl
    subst hsl
    exact slope_add (hS a) (hS b) (hbx a).1.symm (hby a).1.symm (hok ▸ (hbx b).1.symm)
      (hok ▸ (hby b).1.symm)
  | maxpool s groups =>
    simp only [GOp.ok, Array.all_eq_true, decide_eq_true_eq] at hok
    simp only [GOp.slope, Option.some.injEq] at hsl
    subst hsl
    exact slope_maxpool groups hok (hS s)
  | sigmoid s =>
    simp only [GOp.slope, Option.some.injEq] at hsl
    subst hsl
    exact slope_mapOp (hbx s) (hby s) (hS s) (fun _ a b _ _ => sig_slope a b)
  | tanh s =>
    simp only [GOp.slope, Option.some.injEq] at hsl
    subst hsl
    exact slope_mapOp (hbx s) (hby s) (hS s) (fun _ a b _ _ => tanh_slope a b)
  | softmax s => simp [GOp.slope] at hsl
  | softrows s _ => simp [GOp.slope] at hsl
  | mul a b =>
    simp only [GOp.ok, beq_iff_eq] at hok
    simp only [GOp.slope, Option.some.injEq] at hsl
    subst hsl
    exact slope_mul (hbx a) (hby a) (hbx b) (hby b) (hS a) (hS b) hok
  | square s =>
    simp only [GOp.slope, Option.some.injEq] at hsl
    subst hsl
    exact slope_mapOp (hbx s) (hby s) (hS s) (fun _ a b ha hb => square_slope ha hb)
  | exp s =>
    simp only [GOp.slope, Option.some.injEq] at hsl
    subst hsl
    exact slope_mapOp (hbx s) (hby s) (hS s) (fun _ a b ha hb => exp_slope ha hb)
  | recip s =>
    simp only [GOp.slope, Option.some.injEq] at hsl
    subst hsl
    refine slope_scale (hS s) (fun k hk => ?_) (fun k hk => ?_)
    · have h1 : k < (node vx s).size := (hbx s).1 ▸ hk
      have h2 : k < (node vy s).size := (hby s).1 ▸ hk
      simp only [GOp.evalR, at0_map, h1, h2, ite_true]
      exact recip_slope (noZero_of_ok hok k hk (by rw [(hbx s).2.1]; exact h1)) ((hbx s).2.2 k)
        ((hby s).2.2 k)
    · have h1 : ¬ k < (node vx s).size := by rw [← (hbx s).1]; omega
      have h2 : ¬ k < (node vy s).size := by rw [← (hby s).1]; omega
      simp [GOp.evalR, at0_map, h1, h2]
  | sin s =>
    simp only [GOp.slope, Option.some.injEq] at hsl
    subst hsl
    exact slope_mapOp (hbx s) (hby s) (hS s)
      (fun _ a b _ _ => lipschitz_slope Real.abs_sin_sub_sin_le a b)
  | cos s =>
    simp only [GOp.slope, Option.some.injEq] at hsl
    subst hsl
    exact slope_mapOp (hbx s) (hby s) (hS s)
      (fun _ a b _ _ => lipschitz_slope Real.abs_cos_sub_cos_le a b)

/-- What holds along the runs of `gSlopes`: the sizes agree, both runs lie in the boxes, and they
change within the slopes. -/
def SInv (n : ℕ) (dx : ℕ → ℝ) (vx vy : Array (Array ℝ))
    (r : Bool × Array (Array ℚ × Array ℚ) × Array Slopes) : Prop :=
  vx.size = r.2.1.size ∧ vy.size = r.2.1.size ∧ r.2.2.size = r.2.1.size ∧
    (∀ i, BoxA (nodeB r.2.1 i).1 (nodeB r.2.1 i).2 (node vx i)) ∧
    (∀ i, BoxA (nodeB r.2.1 i).1 (nodeB r.2.1 i).2 (node vy i)) ∧
    ∀ i, SlopeOK (nodeS r.2.2 i) n dx (node vx i) (node vy i)

/-- One step keeps `SInv`, if its flag stays true. -/
lemma sinv_step (op : GOp) {n : ℕ} {dx : ℕ → ℝ} {vx vy : Array (Array ℝ)}
    {r : Bool × Array (Array ℚ × Array ℚ) × Array Slopes} (h : SInv n dx vx vy r)
    (hok : (slopeStep n r op).1 = true) :
    SInv n dx (vx.push (op.evalR vx)) (vy.push (op.evalR vy)) (slopeStep n r op) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [slopeStep, Bool.and_eq_true, Option.isSome_iff_exists] at hok
  obtain ⟨⟨_, hop⟩, S', hS'⟩ := hok
  refine ⟨by simp [slopeStep, h1], by simp [slopeStep, h2], by simp [slopeStep, h3],
    push_mem op h1 h4 hop, push_mem op h2 h5 hop, fun i => ?_⟩
  simp only [slopeStep, hS', Option.getD_some]
  unfold nodeS node
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_push, Array.getElem?_push, Array.getElem?_push]
  by_cases hi : i = r.2.1.size
  · subst hi
    simp only [h1, h2, h3, ↓reduceIte, Option.getD_some]
    exact op.slope_mem h4 h5 h6 hop hS'
  · have e1 : ¬ i = r.2.2.size := by omega
    have e2 : ¬ i = vx.size := by omega
    have e3 : ¬ i = vy.size := by omega
    simp only [e1, e2, e3, ↓reduceIte]
    have := h6 i
    unfold nodeS node at this
    rwa [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?] at this

/-- The flag of `gSlopes` only goes from true to false. -/
lemma slopes_flag (n : ℕ) : ∀ (ops : List GOp) (r : Bool × Array (Array ℚ × Array ℚ) ×
    Array Slopes), (ops.foldl (slopeStep n) r).1 = true → r.1 = true
  | [], _, h => h
  | op :: ops, r, h => by
    have := slopes_flag n ops _ h
    simp only [slopeStep, Bool.and_eq_true] at this
    exact this.1.1

/-- Along all the operations. -/
lemma sinv_fold {n : ℕ} {dx : ℕ → ℝ} : ∀ (ops : List GOp) (vx vy : Array (Array ℝ))
    (r : Bool × Array (Array ℚ × Array ℚ) × Array Slopes), SInv n dx vx vy r →
    (ops.foldl (slopeStep n) r).1 = true →
    SInv n dx (ops.foldl (fun vals op => vals.push (op.evalR vals)) vx)
      (ops.foldl (fun vals op => vals.push (op.evalR vals)) vy) (ops.foldl (slopeStep n) r)
  | [], _, _, _, h, _ => h
  | op :: ops, vx, vy, r, h, hok => by
    simp only [List.foldl_cons] at hok ⊢
    exact sinv_fold ops _ _ _ (sinv_step op h (slopes_flag n ops _ hok)) hok

/-- The input changes within the identity slopes. -/
lemma slope_id {l u : Array ℚ} {x y : Array ℝ} (hx : BoxA l u x) (hy : BoxA l u y) :
    SlopeOK (idSlopes l.size) l.size (fun j => at0 y j - at0 x j) x y := by
  intro k
  simp only [idSlopes, rowOf_rangeMap]
  by_cases hk : k < l.size
  · simp only [hk, ↓reduceIte]
    refine ⟨fun j => if j = k then 1 else 0, fun j => ?_, ?_⟩
    · rw [at0_rangeMap]
      by_cases hj : j < l.size
      · simp only [hj, ↓reduceIte]; split_ifs <;> simp
      · have : j ≠ k := by omega
        simp [hj, this]
    · simp only [ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq' (range l.size) k]
      simp only [mem_range.2 hk, ↓reduceIte]
  · have hkx : ¬ k < x.size := by rw [← hx.1]; omega
    have hky : ¬ k < y.size := by rw [← hy.1]; omega
    have ex : at0 x k = 0 := by rw [at0_eq]; simp only [hkx, dite_false]
    have ey : at0 y k = 0 := by rw [at0_eq]; simp only [hky, dite_false]
    simp only [hk, ↓reduceIte]
    rw [ex, ey, sub_self]
    exact slopeRow_zero _ _

/-- **The change of every output between two inputs of the box is a sum of slopes within the
computed rows times the changes of the inputs**: for real inputs `x`, `y` of the box `[l, u]`,
`f_k(y) − f_k(x) = Σ_j s_j (y_j − x_j)` with `s_j` between the rows `k` of `outSlopes`, if they
were computed. -/
theorem gEval_slope (ops : List GOp) {l u : Array ℚ} {x y : Array ℝ} (hx : BoxA l u x)
    (hy : BoxA l u y) (hok : (outSlopes ops l u).1 = true) (k : ℕ) :
    SlopeRow (rowOf (outSlopes ops l u).2.1 k) (rowOf (outSlopes ops l u).2.2 k) l.size
      (fun j => at0 y j - at0 x j) (at0 (gEval ops y) k - at0 (gEval ops x) k) := by
  have h0 : SInv l.size (fun j => at0 y j - at0 x j) #[x] #[y]
      (true, #[(l, u)], #[idSlopes l.size]) := by
    refine ⟨rfl, rfl, rfl, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rcases i with _ | i
      · exact hx
      · simpa [nodeB, node] using boxA_empty
    · rcases i with _ | i
      · exact hy
      · simpa [nodeB, node] using boxA_empty
    · rcases i with _ | i
      · exact slope_id hx hy
      · intro k
        simpa [nodeS, node, rowOf, at0_empty] using slopeRow_zero l.size _
  exact (sinv_fold ops _ _ _ h0 hok).2.2.2.2.2 ops.length k

/-- **A Lipschitz bound**: if `L_j` is at least `max(−lo_j, hi_j)` for every input, the change
is at most `Σ_j L_j |dx_j|`. -/
theorem abs_sub_le_lipschitz {lo hi : Array ℚ} {n : ℕ} {dx : ℕ → ℝ} {d : ℝ}
    (h : SlopeRow lo hi n dx d) (L : ℕ → ℝ)
    (hL : ∀ j < n, ((max (-at0 lo j) (at0 hi j) : ℚ) : ℝ) ≤ L j) :
    |d| ≤ ∑ j ∈ range n, L j * |dx j| := by
  obtain ⟨s, hs, rfl⟩ := h
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hLj := hL j (mem_range.1 hj)
  push_cast at hLj
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
  · linarith [(hs j).1, le_max_left (-((at0 lo j : ℚ) : ℝ)) ((at0 hi j : ℚ) : ℝ)]
  · linarith [(hs j).2, le_max_right (-((at0 lo j : ℚ) : ℝ)) ((at0 hi j : ℚ) : ℝ)]

/-- **Monotonicity**: if every input moves the way its slopes allow (up where the least slope is
at least 0, down where the greatest is at most 0, or not at all), the change is at least 0. -/
theorem le_of_slope_nonneg {lo hi : Array ℚ} {n : ℕ} {dx : ℕ → ℝ} {d : ℝ}
    (h : SlopeRow lo hi n dx d)
    (hm : ∀ j < n, (0 ≤ at0 lo j ∧ 0 ≤ dx j) ∨ (at0 hi j ≤ 0 ∧ dx j ≤ 0) ∨ dx j = 0) :
    0 ≤ d := by
  obtain ⟨s, hs, rfl⟩ := h
  refine sum_nonneg fun j hj => ?_
  rcases hm j (mem_range.1 hj) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · have : (0 : ℝ) ≤ ((at0 lo j : ℚ) : ℝ) := by exact_mod_cast h1
    exact mul_nonneg (by linarith [(hs j).1]) h2
  · have : ((at0 hi j : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h1
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hs j).2]) h2
  · simp [h1]

end NeuralNet

end Englib
