/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.ExpInt.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Rat.Floor

/-!
# Quick bounds for the exponential, in integers

Fractions below and above `e^q`, as `Englib.Core.Elementary.Exp` gives, for checks that need many
of them (the activations of a neural network). The numbers are integers over `2^100`, and each step
rounds to the safe side: the argument is halved until it is at most 1, the series is summed by
Horner's rule, and the result is squared as many times.

## Main statements

* `ExpInt.expLo_le`: **`expLo q ≤ e^q`**.
* `ExpInt.le_expHi`: **`e^q ≤ expHi q`**.

## Implementation notes

`serLo r n p` bounds `Σ_{i < n} ρ^i / i! + ρ^n / n! · p` from below, with `ρ` and `p` on the grid.
So from `p = 1` it is below `e^ρ`; `serHi`, from `p = 2`, is above it by `Real.exp_bound'`.

## Tags

exponential, Taylor series, fixed point, interval arithmetic, verified bounds

## Summary

- Contents: bounds of `e^q` in integer arithmetic, for checks that need many of them
- Results: **`expLo q ≤ e^q ≤ expHi q`**, within about `10⁻²⁷` of the value
-/

@[expose] public section

open Finset

namespace Englib

namespace ExpInt

lemma one_pos : (0 : ℤ) < one := by unfold one; positivity

lemma one_posR : (0 : ℝ) < (one : ℤ) := by exact_mod_cast one_pos

lemma ediv_le {a b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ a / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℤ) := by
  have := ediv_le (a := -a) hb
  unfold cdiv
  push_cast at this ⊢
  rw [neg_div] at this
  linarith

/-- `Σ_{i < n} ρ^i / i! + ρ^n / n! · p`. -/
noncomputable def ser (ρ : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ range n, ρ ^ i / i.factorial + ρ ^ n / n.factorial * p

lemma ser_step (ρ : ℝ) (n : ℕ) (p : ℝ) : ser ρ n (1 + ρ * p / (n + 1 : ℕ)) = ser ρ (n + 1) p := by
  unfold ser
  rw [sum_range_succ, Nat.factorial_succ]
  have h1 : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast at h2 ⊢
  field_simp
  ring

lemma ser_mono {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) {p q : ℝ} (h : p ≤ q) : ser ρ n p ≤ ser ρ n q := by
  unfold ser
  have : 0 ≤ ρ ^ n / n.factorial := by positivity
  linarith [mul_le_mul_of_nonneg_left h this]

lemma step_eq (r p : ℤ) (n : ℕ) : ((r * p : ℤ) : ℝ) / (((n + 1 : ℕ) * one : ℤ) : ℝ) / (one : ℤ) =
    (r : ℝ) / (one : ℤ) * ((p : ℝ) / (one : ℤ)) / (n + 1 : ℕ) := by
  have h1 := one_posR.ne'
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast at h2 ⊢
  field_simp

lemma den_pos (n : ℕ) : (0 : ℤ) < (n + 1 : ℕ) * one := by
  have := one_pos
  positivity

lemma serLo_le {r : ℤ} (hr : 0 ≤ r) : ∀ (n : ℕ) (p : ℤ),
    ((serLo r n p : ℤ) : ℝ) / (one : ℤ) ≤ ser ((r : ℝ) / (one : ℤ)) n ((p : ℝ) / (one : ℤ))
  | 0, p => by simp [serLo, ser]
  | n + 1, p => by
    have hρ : (0 : ℝ) ≤ (r : ℝ) / (one : ℤ) := div_nonneg (by exact_mod_cast hr) one_posR.le
    refine (serLo_le hr n _).trans ?_
    rw [← ser_step]
    refine ser_mono hρ n ?_
    have h := (div_le_div_iff_of_pos_right one_posR).2 (ediv_le (a := r * p) (den_pos n))
    rw [step_eq] at h
    rw [Int.cast_add, add_div, div_self one_posR.ne']
    linarith

lemma le_serHi {r : ℤ} (hr : 0 ≤ r) : ∀ (n : ℕ) (p : ℤ),
    ser ((r : ℝ) / (one : ℤ)) n ((p : ℝ) / (one : ℤ)) ≤ ((serHi r n p : ℤ) : ℝ) / (one : ℤ)
  | 0, p => by simp [serHi, ser]
  | n + 1, p => by
    have hρ : (0 : ℝ) ≤ (r : ℝ) / (one : ℤ) := div_nonneg (by exact_mod_cast hr) one_posR.le
    refine le_trans ?_ (le_serHi hr n _)
    rw [← ser_step]
    refine ser_mono hρ n ?_
    have h := (div_le_div_iff_of_pos_right one_posR).2 (le_cdiv (a := r * p) (den_pos n))
    rw [step_eq] at h
    rw [Int.cast_add, add_div, div_self one_posR.ne']
    linarith

lemma serLo_ge {r : ℤ} (hr : 0 ≤ r) : ∀ (n : ℕ) (p : ℤ), one ≤ p → one ≤ serLo r n p
  | 0, _, h => h
  | n + 1, p, h => serLo_ge hr n _ (by
      have : 0 ≤ r * p / ((n + 1 : ℕ) * one) :=
        Int.ediv_nonneg (mul_nonneg hr (one_pos.le.trans h)) (den_pos n).le
      linarith)

lemma sqLo_ge : ∀ (k : ℕ) (p : ℤ), one ≤ p → one ≤ sqLo k p
  | 0, _, h => h
  | k + 1, p, h => sqLo_ge k _ (by
      rw [Int.le_ediv_iff_mul_le one_pos]
      exact mul_le_mul h h one_pos.le (one_pos.le.trans h))

lemma sqLo_le : ∀ (k : ℕ) (p : ℤ) (y : ℝ), 0 ≤ p → (p : ℝ) / (one : ℤ) ≤ Real.exp y →
    ((sqLo k p : ℤ) : ℝ) / (one : ℤ) ≤ Real.exp (y * 2 ^ k)
  | 0, p, y, _, h => by simpa [sqLo] using h
  | k + 1, p, y, h0, h => by
    have hp : (0 : ℝ) ≤ (p : ℝ) / (one : ℤ) := div_nonneg (by exact_mod_cast h0) one_posR.le
    have := sqLo_le k (p * p / one) (y * 2)
      (Int.ediv_nonneg (mul_nonneg h0 h0) one_pos.le) (by
        have h1 := (div_le_div_iff_of_pos_right one_posR).2 (ediv_le (a := p * p) one_pos)
        refine h1.trans ?_
        rw [mul_two, Real.exp_add]
        have h2 := mul_le_mul h h hp (Real.exp_pos y).le
        refine le_trans (le_of_eq ?_) h2
        push_cast; ring)
    simpa [sqLo, pow_succ, mul_assoc, mul_comm] using this

lemma le_sqHi : ∀ (k : ℕ) (p : ℤ) (y : ℝ), Real.exp y ≤ (p : ℝ) / (one : ℤ) →
    Real.exp (y * 2 ^ k) ≤ ((sqHi k p : ℤ) : ℝ) / (one : ℤ)
  | 0, p, y, h => by simpa [sqHi] using h
  | k + 1, p, y, h => by
    have := le_sqHi k (cdiv (p * p) one) (y * 2) (by
        have h1 := (div_le_div_iff_of_pos_right one_posR).2 (le_cdiv (a := p * p) one_pos)
        refine le_trans ?_ h1
        rw [mul_two, Real.exp_add]
        have h2 := mul_le_mul h h (Real.exp_pos y).le ((Real.exp_pos y).le.trans h)
        refine h2.trans (le_of_eq ?_)
        push_cast; ring)
    simpa [sqHi, pow_succ, mul_assoc, mul_comm] using this

/-- The halved argument is at most 1. -/
lemma halvings_spec {x : ℚ} : x ≤ 2 ^ halvings x := by
  unfold halvings
  split_ifs with h
  · simpa using h
  · have h1 : x ≤ (x.ceil.toNat : ℚ) := by
      have h2 : x ≤ (x.ceil : ℚ) := Rat.le_ceil
      have h3 : (x.ceil : ℚ) ≤ (x.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat _
      exact h2.trans h3
    refine h1.trans ?_
    exact_mod_cast (Nat.lt_log2_self (n := x.ceil.toNat)).le

/-- The halved argument, on the grid. -/
lemma arg_eq (x : ℚ) (k : ℕ) :
    ((x.num * one : ℤ) : ℝ) / (((x.den * 2 ^ k : ℕ) : ℤ) : ℝ) / (one : ℤ) =
    (x : ℝ) / 2 ^ k := by
  have h1 := one_posR.ne'
  have h2 : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have h3 : (x : ℝ) = x.num / x.den := by exact_mod_cast (Rat.num_div_den x).symm
  rw [h3]
  push_cast
  field_simp

lemma argDen_pos (x : ℚ) (k : ℕ) : (0 : ℤ) < ((x.den * 2 ^ k : ℕ) : ℤ) := by
  have := x.den_pos
  positivity

lemma lo_ge {x : ℚ} (h : 0 ≤ x) : one ≤ lo x := by
  unfold lo
  exact sqLo_ge _ _ (serLo_ge (Int.ediv_nonneg (mul_nonneg (Rat.num_nonneg.2 h) one_pos.le)
    (argDen_pos _ _).le) _ _ le_rfl)

/-- **The lower bound for `x ≥ 0`.** -/
lemma lo_le {x : ℚ} (h : 0 ≤ x) : ((lo x : ℤ) : ℝ) / (one : ℤ) ≤ Real.exp x := by
  unfold lo
  dsimp only
  set k := halvings x
  set r := x.num * one / ((x.den * 2 ^ k : ℕ) : ℤ) with hrdef
  have hr : 0 ≤ r := Int.ediv_nonneg (mul_nonneg (Rat.num_nonneg.2 h) one_pos.le)
    (argDen_pos _ _).le
  have hρ : (0 : ℝ) ≤ (r : ℝ) / (one : ℤ) := div_nonneg (by exact_mod_cast hr) one_posR.le
  have hrx : (r : ℝ) / (one : ℤ) ≤ (x : ℝ) / 2 ^ k := by
    have := (div_le_div_iff_of_pos_right one_posR).2 (ediv_le (a := x.num * one) (argDen_pos x k))
    rwa [arg_eq] at this
  have h1 := serLo_le hr terms one
  have h2 : ser ((r : ℝ) / (one : ℤ)) terms (((one : ℤ) : ℝ) / (one : ℤ)) ≤
      Real.exp ((r : ℝ) / (one : ℤ)) := by
    rw [div_self one_posR.ne', ser, mul_one, ← sum_range_succ]
    exact Real.sum_le_exp_of_nonneg hρ _
  have h3 := sqLo_le k _ _ (one_pos.le.trans (serLo_ge hr terms one le_rfl))
    ((h1.trans h2).trans (Real.exp_le_exp.2 hrx))
  rwa [div_mul_cancel₀ _ (by positivity)] at h3

/-- **The upper bound for `x ≥ 0`.** -/
lemma le_hi {x : ℚ} (h : 0 ≤ x) : Real.exp x ≤ ((hi x : ℤ) : ℝ) / (one : ℤ) := by
  unfold hi
  dsimp only
  set k := halvings x with hk
  set r := cdiv (x.num * one) ((x.den * 2 ^ k : ℕ) : ℤ) with hrdef
  have hrx : (x : ℝ) / 2 ^ k ≤ (r : ℝ) / (one : ℤ) := by
    have := (div_le_div_iff_of_pos_right one_posR).2 (le_cdiv (a := x.num * one) (argDen_pos x k))
    rwa [arg_eq] at this
  have hx0 : (0 : ℝ) ≤ (x : ℝ) / 2 ^ k := div_nonneg (by exact_mod_cast h) (by positivity)
  have hρ : (0 : ℝ) ≤ (r : ℝ) / (one : ℤ) := hx0.trans hrx
  have hr : 0 ≤ r := by
    have := (le_div_iff₀ one_posR).1 hρ
    rw [zero_mul] at this; exact_mod_cast this
  -- the rounded argument is still at most 1
  have hr1 : (r : ℝ) / (one : ℤ) ≤ 1 := by
    rw [div_le_one one_posR]
    have hle : r ≤ one := by
      have hs := halvings_spec (x := x)
      rw [← hk] at hs
      have h1 : x.num ≤ ((x.den * 2 ^ k : ℕ) : ℤ) := by
        have h2 : (x.num : ℚ) ≤ x.den * 2 ^ k := by
          have := mul_le_mul_of_nonneg_left hs (show (0 : ℚ) ≤ x.den by positivity)
          rwa [Rat.den_mul_eq_num] at this
        exact_mod_cast h2
      rw [hrdef, cdiv, neg_le, Int.le_ediv_iff_mul_le (argDen_pos x k)]
      nlinarith [mul_le_mul_of_nonneg_right h1 one_pos.le]
    exact_mod_cast hle
  have h1 := le_serHi hr terms (2 * one)
  have h2 : Real.exp ((r : ℝ) / (one : ℤ)) ≤
      ser ((r : ℝ) / (one : ℤ)) terms (((2 * one : ℤ) : ℝ) / (one : ℤ)) := by
    have e : (((2 * one : ℤ) : ℝ) / (one : ℤ)) = 2 := by
      have := one_posR.ne'
      push_cast at this ⊢; field_simp
    rw [e, ser]
    refine (Real.exp_bound' hρ hr1 (n := terms) (by norm_num [terms])).trans ?_
    have hq : (0 : ℝ) ≤ ((r : ℝ) / (one : ℤ)) ^ terms / terms.factorial := by positivity
    have : ((r : ℝ) / (one : ℤ)) ^ terms * ((terms : ℝ) + 1) / (terms.factorial * terms) ≤
        ((r : ℝ) / (one : ℤ)) ^ terms / terms.factorial * 2 := by
      have e2 : ((r : ℝ) / (one : ℤ)) ^ terms * ((terms : ℝ) + 1) / (terms.factorial * terms) =
          ((r : ℝ) / (one : ℤ)) ^ terms / terms.factorial * (((terms : ℝ) + 1) / terms) := by
        ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left (by norm_num [terms]) hq
    linarith
  have h3 := le_sqHi k _ _ ((Real.exp_le_exp.2 hrx).trans (h2.trans h1))
  rwa [div_mul_cancel₀ _ (by positivity)] at h3

lemma ratio_cast (a b : ℤ) : (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = (a : ℝ) / b := by push_cast; rfl

/-- **`expLo q ≤ e^q`.** -/
theorem expLo_le (q : ℚ) : (expLo q : ℝ) ≤ Real.exp q := by
  unfold expLo
  split_ifs with h
  · rw [ratio_cast]; exact lo_le h
  · have h' : 0 ≤ -q := by linarith
    have h1 := le_hi h'
    rw [ratio_cast, ← one_div_div, show (q : ℝ) = -((-q : ℚ) : ℝ) by push_cast; ring, Real.exp_neg,
      ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) h1

/-- **`e^q ≤ expHi q`.** -/
theorem le_expHi (q : ℚ) : Real.exp q ≤ (expHi q : ℝ) := by
  unfold expHi
  split_ifs with h
  · rw [ratio_cast]; exact le_hi h
  · have h' : 0 ≤ -q := by linarith
    have h1 := lo_le h'
    have h2 : (0 : ℝ) < ((lo (-q) : ℤ) : ℝ) / (one : ℤ) :=
      div_pos (by exact_mod_cast one_pos.trans_le (lo_ge h')) one_posR
    rw [ratio_cast, ← one_div_div, show (q : ℝ) = -((-q : ℚ) : ℝ) by push_cast; ring, Real.exp_neg,
      ← one_div]
    exact one_div_le_one_div_of_le h2 h1

/-- The lower bound is at least 0. -/
lemma expLo_nonneg (q : ℚ) : 0 ≤ expLo q := by
  unfold expLo
  have h1 : (0 : ℚ) ≤ one := by exact_mod_cast one_pos.le
  split_ifs with h
  · exact div_nonneg (by exact_mod_cast one_pos.le.trans (lo_ge h)) h1
  · have h' : 0 ≤ -q := by linarith
    have h2 := (Real.exp_pos ((-q : ℚ) : ℝ)).trans_le (le_hi h')
    have h3 : (0 : ℝ) < ((hi (-q) : ℤ) : ℝ) := by
      rwa [div_pos_iff_of_pos_right one_posR] at h2
    exact div_nonneg h1 (by exact_mod_cast h3.le)

end ExpInt

end Englib
