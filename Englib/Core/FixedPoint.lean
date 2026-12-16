/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Intervals of fixed-point numbers, rounded outward

An interval `Fix` holds two integers `lo` and `hi`, read as `lo / 2^p` and `hi / 2^p` for a
precision `p`. Sums are exact; a product or a quotient by a whole number is rounded outward to the
grid `2^-p` (the lower end down, the upper end up), so the interval still holds the true value.
Its numbers stay about `p` bits long, and each operation is a few operations on integers, with no
greatest common divisor to compute as with fractions.

This is for long computations whose exact fractions grow, such as a Taylor series: one series
of `sin` with 40 terms takes about 10 µs on integers scaled by `2¹⁰⁰`, 150 µs on fractions rounded
at each step and 600 µs on exact fractions (measured 2026-12).

## Main definitions

* `Fix`: two integers, the ends of an interval on the grid `2^-p`.
* `Fix.Mem p x I`: the real number `x` lies in `I`.
* `Fix.ofRat`, `Fix.add`, `Fix.scale`, `Fix.mul`, `Fix.divNat`: an interval around a fraction;
  sum; product by an integer; product, rounded outward; quotient by a whole number, rounded
  outward.

## Main statements

* `Fix.mem_ofRat`, `Fix.mem_add`, `Fix.mem_scale`, `Fix.mem_mul`, `Fix.mem_divNat`: **each
  operation keeps the true value inside**.

## Implementation notes

Rounding down is the integer quotient `Int.ediv` (which rounds down for a positive divisor);
rounding up is `-((-a) / d)`. The width of the result is computed, not proved: a long
computation must check that it is small enough for its purpose.

## Tags

interval arithmetic, fixed point, outward rounding, verified computation

## Summary

- Contents: intervals with ends on the grid `2^-p`, rounded outward
- Results: **sums, products and quotients by whole numbers keep the true value inside**
-/

@[expose] public section

namespace Englib

/-- An interval `[lo / 2^p, hi / 2^p]`; the precision `p` is given to each operation. -/
structure Fix where
  /-- Lower end, times `2^p`. -/
  lo : ℤ
  /-- Upper end, times `2^p`. -/
  hi : ℤ

namespace Fix

/-- `a / d` rounded down (for `d > 0`). -/
def divDown (a d : ℤ) : ℤ := a / d

/-- `a / d` rounded up (for `d > 0`). -/
def divUp (a d : ℤ) : ℤ := -((-a) / d)

lemma divDown_le {a d : ℤ} (hd : 0 < d) : ((divDown a d : ℤ) : ℝ) ≤ (a : ℝ) / d := by
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast Int.ediv_mul_le a hd.ne'

lemma le_divUp {a d : ℤ} (hd : 0 < d) : (a : ℝ) / d ≤ ((divUp a d : ℤ) : ℝ) := by
  have h := divDown_le (a := -a) hd
  simp only [divDown] at h
  simp only [divUp]
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

/-- The real number `x` lies in `I`, read with precision `p`. -/
def Mem (p : ℕ) (x : ℝ) (I : Fix) : Prop :=
  (I.lo : ℝ) / 2 ^ p ≤ x ∧ x ≤ (I.hi : ℝ) / 2 ^ p

/-- The interval around a fraction `q`: `⌊q 2^p⌋` and `⌈q 2^p⌉`. -/
def ofRat (p : ℕ) (q : ℚ) : Fix := ⟨⌊q * (2 : ℚ) ^ p⌋, ⌈q * (2 : ℚ) ^ p⌉⟩

/-- **A fraction lies in its interval.** -/
theorem mem_ofRat (p : ℕ) (q : ℚ) : Mem p q (ofRat p q) := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  have f : ((⌊q * (2 : ℚ) ^ p⌋ : ℤ) : ℚ) ≤ q * (2 : ℚ) ^ p := Int.floor_le _
  have c : q * (2 : ℚ) ^ p ≤ ((⌈q * (2 : ℚ) ^ p⌉ : ℤ) : ℚ) := Int.le_ceil _
  have f' : (((⌊q * (2 : ℚ) ^ p⌋ : ℤ) : ℚ) : ℝ) ≤ ((q * (2 : ℚ) ^ p : ℚ) : ℝ) := by
    exact_mod_cast f
  have c' : ((q * (2 : ℚ) ^ p : ℚ) : ℝ) ≤ (((⌈q * (2 : ℚ) ^ p⌉ : ℤ) : ℚ) : ℝ) := by
    exact_mod_cast c
  rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at f'
  rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at c'
  simp only [Mem, ofRat]
  exact ⟨(div_le_iff₀ h2).2 f', (le_div_iff₀ h2).2 c'⟩

/-- The interval `[a, a]` for a whole number `a`: `a 2^p` at both ends. -/
def ofInt (p : ℕ) (a : ℤ) : Fix := ⟨a * 2 ^ p, a * 2 ^ p⟩

/-- **A whole number lies in its interval.** -/
theorem mem_ofInt (p : ℕ) (a : ℤ) : Mem p a (ofInt p a) := by
  have h2 : (2 : ℝ) ^ p ≠ 0 := by positivity
  simp only [Mem, ofInt]
  push_cast
  rw [mul_div_assoc, div_self h2, mul_one]
  exact ⟨le_rfl, le_rfl⟩

/-- Sum (exact). -/
def add (I J : Fix) : Fix := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- **Sum.** -/
theorem mem_add {p : ℕ} {x y : ℝ} {I J : Fix} (hx : Mem p x I) (hy : Mem p y J) :
    Mem p (x + y) (add I J) := by
  simp only [Mem, add, Int.cast_add, add_div] at hx hy ⊢
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Product by an integer `w` (exact). -/
def scale (w : ℤ) (I : Fix) : Fix := if 0 ≤ w then ⟨w * I.lo, w * I.hi⟩ else ⟨w * I.hi, w * I.lo⟩

/-- **Product by an integer.** -/
theorem mem_scale {p : ℕ} {x : ℝ} {I : Fix} (w : ℤ) (hx : Mem p x I) :
    Mem p (w * x) (scale w I) := by
  simp only [Mem] at hx
  unfold scale
  split_ifs with hw
  · have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
    simp only [Mem, Int.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hw', mul_le_mul_of_nonneg_left hx.2 hw'⟩
  · have hw' : (w : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hw).le
    simp only [Mem, Int.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hw', mul_le_mul_of_nonpos_left hx.1 hw'⟩

/-- Product, rounded outward: the smallest and largest of the four products of ends, divided by
`2^p` (rounded down and up). -/
def mul (p : ℕ) (I J : Fix) : Fix :=
  let a := I.lo * J.lo
  let b := I.lo * J.hi
  let c := I.hi * J.lo
  let d := I.hi * J.hi
  ⟨divDown (min (min a b) (min c d)) (2 ^ p), divUp (max (max a b) (max c d)) (2 ^ p)⟩

/-- `x y` lies between `a y` and `b y` when `x ∈ [a, b]`. -/
lemma mul_right_mem {x a b : ℝ} (hx : a ≤ x ∧ x ≤ b) (y : ℝ) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 hy),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 hy)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 hy),
      le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 hy)⟩

/-- **Product.** -/
theorem mem_mul {p : ℕ} {x y : ℝ} {I J : Fix} (hx : Mem p x I) (hy : Mem p y J) :
    Mem p (x * y) (mul p I J) := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  have hd : (0 : ℤ) < 2 ^ p := by positivity
  -- Work with `X = x 2^p` and `Y = y 2^p`, whose ends are the integers.
  set X := x * 2 ^ p with hX
  set Y := y * 2 ^ p with hY
  have hx' : (I.lo : ℝ) ≤ X ∧ X ≤ I.hi := by
    simp only [Mem] at hx
    exact ⟨(div_le_iff₀ h2).1 hx.1, (le_div_iff₀ h2).1 hx.2⟩
  have hy' : (J.lo : ℝ) ≤ Y ∧ Y ≤ J.hi := by
    simp only [Mem] at hy
    exact ⟨(div_le_iff₀ h2).1 hy.1, (le_div_iff₀ h2).1 hy.2⟩
  obtain ⟨l, u⟩ := mul_right_mem hx' Y
  obtain ⟨la, ua⟩ := mul_right_mem hy' (I.lo : ℝ)
  obtain ⟨lb, ub⟩ := mul_right_mem hy' (I.hi : ℝ)
  simp only [mul_comm _ (I.lo : ℝ), mul_comm _ (I.hi : ℝ)] at la ua lb ub
  have lo : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
      ≤ X * Y := by
    push_cast
    exact (min_le_min la lb).trans l
  have hi : X * Y ≤
      ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
    push_cast
    exact u.trans (max_le_max ua ub)
  have e : x * y = X * Y / 2 ^ p / 2 ^ p := by
    rw [hX, hY]; field_simp
  have dl := divDown_le (a := min (min (I.lo * J.lo) (I.lo * J.hi))
    (min (I.hi * J.lo) (I.hi * J.hi))) hd
  have du := le_divUp (a := max (max (I.lo * J.lo) (I.lo * J.hi))
    (max (I.hi * J.lo) (I.hi * J.hi))) hd
  push_cast at dl du
  simp only [Mem, mul]
  rw [e]
  constructor
  · apply div_le_div_of_nonneg_right _ h2.le
    exact dl.trans (div_le_div_of_nonneg_right (by exact_mod_cast lo) h2.le)
  · apply div_le_div_of_nonneg_right _ h2.le
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hi) h2.le).trans du

/-- Quotient by a whole number `n > 0`, rounded outward. -/
def divNat (I : Fix) (n : ℕ) : Fix := ⟨divDown I.lo n, divUp I.hi n⟩

/-- **Quotient by a whole number.** -/
theorem mem_divNat {p : ℕ} {x : ℝ} {I : Fix} {n : ℕ} (hn : 0 < n) (hx : Mem p x I) :
    Mem p (x / n) (divNat I n) := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℤ) < n := by exact_mod_cast hn
  have dl := divDown_le (a := I.lo) hd
  have du := le_divUp (a := I.hi) hd
  push_cast at dl du
  simp only [Mem, divNat] at hx ⊢
  constructor
  · calc ((divDown I.lo n : ℤ) : ℝ) / 2 ^ p ≤ (I.lo : ℝ) / n / 2 ^ p :=
          div_le_div_of_nonneg_right dl h2.le
      _ = (I.lo : ℝ) / 2 ^ p / n := div_right_comm _ _ _
      _ ≤ x / n := div_le_div_of_nonneg_right hx.1 hn'.le
  · calc x / n ≤ (I.hi : ℝ) / 2 ^ p / n := div_le_div_of_nonneg_right hx.2 hn'.le
      _ = (I.hi : ℝ) / n / 2 ^ p := div_right_comm _ _ _
      _ ≤ ((divUp I.hi n : ℤ) : ℝ) / 2 ^ p := div_le_div_of_nonneg_right du h2.le

end Fix

end Englib
