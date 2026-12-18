/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Trig.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Englib.Core.Elementary.Round
public import Englib.Core.Elementary.Factorial
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.FixedPoint
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Rat.Floor

/-!
# Exact bounds for sine, cosine and π

Fractions that a checker can compute exactly and that lie below or above `sin c`, `cos c` and
`π`. They let interval checks use angles: the components of a force, the projection of a member,
the phase of an alternating current, the position of a crank.

## Main definitions

* `TrigBounds.piLo`, `TrigBounds.piHi`: fractions below and above `π` (20 decimals).
* `TrigBounds.sinSum r`, `TrigBounds.cosSum r`: Taylor sums of `sin r` and `cos r`.
* `TrigBounds.reduce c`: `c` minus a whole number of turns `2 piLo`, to keep the sums small.
* `TrigBounds.sinCos c`: values and error bounds of `sin c` and `cos c`, from one series;
  `TrigBounds.sinApprox c` and `TrigBounds.cosApprox c` are its two halves.
* `TrigBounds.atanLo c`, `TrigBounds.atanHi c`, `TrigBounds.asinLo c`, `TrigBounds.asinHi c`:
  fractions below and above `arctan c` and `arcsin c`.

## Main statements

* `TrigBounds.piLo_lt`, `TrigBounds.lt_piHi`: **`piLo < π < piHi`**.
* `TrigBounds.abs_sin_sub_le`, `TrigBounds.abs_cos_sub_le`: **`|sin c − value| ≤ error`** and the
  same for `cos`, for every fraction `c` whose reduced angle is small enough (else the bound is
  the trivial one, `1`).
* `TrigBounds.atanLo_le`, `TrigBounds.le_atanHi`, `TrigBounds.asinLo_le`, `TrigBounds.le_asinHi`:
  **the bounds of `arctan` and `arcsin` are right**.

## Implementation notes

Both sums come from the series of `exp (r i)` with 40 terms, and its error bound
`Complex.exp_bound'` (valid when `|r| ≤ 20.5`). The angle is first reduced by whole turns, using
`piLo`; the error of `piLo` (at most `10⁻²⁰`) is added for each turn. For an angle of a few turns
the error is about `10⁻¹⁹`.

The sums are computed on intervals of fixed-point numbers (`Core.FixedPoint`, grid `2⁻¹⁰⁰`),
rounded outward at each step, so the numbers stay short and the bound stays right (exact
fractions grow to about 3,000 bits, 60 times slower). The value is the lower end of the interval
of the sum; its width is added to the error.

For `arctan c` and `arcsin c` a guess `g` is found in floating point, then checked: `g` is below
`arctan c` when `tan g ≤ c` (as `arctan` grows and undoes `tan` on `(−π/2, π/2)`), and `tan g ≤ c`
is checked with the bounds of `sin g` and `cos g`. When a check fails, the bound falls back to
`±piHi / 2`, which is always right. So the bounds are within about `10⁻⁹` when the check passes.

## Tags

sine, cosine, pi, Taylor series, interval arithmetic, verified bounds

## Summary

- Contents: exact bounds for `sin`, `cos` and `π`
- Results: **`sin c` and `cos c` within a proved error, about 10⁻¹⁹; `piLo < π < piHi`**
-/

@[expose] public section

open Finset

namespace Englib

namespace TrigBounds

/-- **`piLo < π`.** -/
theorem piLo_lt : (piLo : ℝ) < Real.pi := by
  have h := Real.pi_gt_d20
  simp only [piLo]
  push_cast
  norm_num at h ⊢
  linarith

/-- **`π < piHi`.** -/
theorem lt_piHi : Real.pi < (piHi : ℝ) := by
  have h := Real.pi_lt_d20
  simp only [piHi]
  push_cast
  norm_num at h ⊢
  linarith

lemma I_pow (m : ℕ) : Complex.I ^ m = ⟨((ipow m).1 : ℝ), ((ipow m).2 : ℝ)⟩ := by
  induction m with
  | zero => apply Complex.ext <;> simp [ipow]
  | succ m ih =>
    rw [pow_succ, ih]
    apply Complex.ext <;> simp [ipow]

/-- Taylor sum of `cos r`: the real part of `∑ (r i)ᵐ / m!`. -/
def cosSum (r : ℚ) : ℚ := ∑ m ∈ range terms, r ^ m / m.factorial * (ipow m).1

/-- The checker's `cosSumQ` (over `ℚ`, in `Defs`) is `cosSum`. -/
theorem cosSumQ_eq (r : ℚ) :
    cosSumQ r = cosSum r :=
  by simp only [cosSumQ, cosSum, Fin.sum_ofFn, Finset.sum_range, Englib.fact_eq]

/-- Taylor sum of `sin r`: the imaginary part of `∑ (r i)ᵐ / m!`. -/
def sinSum (r : ℚ) : ℚ := ∑ m ∈ range terms, r ^ m / m.factorial * (ipow m).2

/-- The checker's `sinSumQ` (over `ℚ`, in `Defs`) is `sinSum`. -/
theorem sinSumQ_eq (r : ℚ) :
    sinSumQ r = sinSum r :=
  by simp only [sinSumQ, sinSum, Fin.sum_ofFn, Finset.sum_range, Englib.fact_eq]

/-- Error bound of both sums: `2 |r|ⁿ / n!`. -/
def tail (r : ℚ) : ℚ := |r| ^ terms / terms.factorial * 2

/-- The checker's `tailQ` (over `ℚ`, in `Defs`) is `tail`. -/
theorem tailQ_eq (r : ℚ) :
    tailQ r = tail r := by simp only [tailQ, tail, Rat.abs_eq_abs, Englib.fact_eq]

lemma sum_eq (r : ℚ) : ∑ m ∈ range terms, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
    ⟨(cosSum r : ℝ), (sinSum r : ℝ)⟩ := by
  apply Complex.ext
  · rw [Complex.re_sum]
    simp only [cosSum]
    push_cast
    refine sum_congr rfl fun m _ => ?_
    rw [mul_pow, I_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_natCast, mul_comm, mul_div_assoc, ← Complex.ofReal_div]
    rw [Complex.re_mul_ofReal]
    ring
  · rw [Complex.im_sum]
    simp only [sinSum]
    push_cast
    refine sum_congr rfl fun m _ => ?_
    rw [mul_pow, I_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_natCast, mul_comm, mul_div_assoc, ← Complex.ofReal_div]
    rw [Complex.im_mul_ofReal]
    ring

lemma norm_exp_sub_le {r : ℚ} (hr : |r| / (terms + 1) ≤ 1 / 2) :
    ‖Complex.exp ((r : ℝ) * Complex.I) - ⟨(cosSum r : ℝ), (sinSum r : ℝ)⟩‖ ≤ (tail r : ℝ) := by
  have hn : ‖((r : ℝ) : ℂ) * Complex.I‖ = |(r : ℝ)| := by simp
  have hx : ‖((r : ℝ) : ℂ) * Complex.I‖ / (terms.succ : ℝ) ≤ 1 / 2 := by
    rw [hn]
    have : ((|r| / (terms + 1) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hr
    push_cast at this
    simpa using this
  have h := Complex.exp_bound' hx
  rw [hn] at h
  have e : ∑ m ∈ range terms, (((r : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ⟨(cosSum r : ℝ), (sinSum r : ℝ)⟩ := by
    rw [← sum_eq]
    simp
  rw [e] at h
  simpa [tail] using h

/-- Error of the sine sum. -/
lemma abs_sin_sub_sinSum {r : ℚ} (hr : |r| / (terms + 1) ≤ 1 / 2) :
    |Real.sin r - (sinSum r : ℝ)| ≤ (tail r : ℝ) := by
  have h := norm_exp_sub_le hr
  rw [← Complex.exp_ofReal_mul_I_im]
  refine le_trans ?_ h
  have := Complex.abs_im_le_norm
    (Complex.exp ((r : ℝ) * Complex.I) - ⟨(cosSum r : ℝ), (sinSum r : ℝ)⟩)
  simpa using this

/-- Error of the cosine sum. -/
lemma abs_cos_sub_cosSum {r : ℚ} (hr : |r| / (terms + 1) ≤ 1 / 2) :
    |Real.cos r - (cosSum r : ℝ)| ≤ (tail r : ℝ) := by
  have h := norm_exp_sub_le hr
  rw [← Complex.exp_ofReal_mul_I_re]
  refine le_trans ?_ h
  have := Complex.abs_re_le_norm
    (Complex.exp ((r : ℝ) * Complex.I) - ⟨(cosSum r : ℝ), (sinSum r : ℝ)⟩)
  simpa using this

lemma ipow_eq (m : ℕ) : ipow m = (((ipowZ m).1 : ℚ), ((ipowZ m).2 : ℚ)) := by
  induction m with
  | zero => simp [ipow, ipowZ]
  | succ m ih => simp [ipow, ipowZ, ih]

lemma mem_zero : Fix.Mem prec 0 ⟨0, 0⟩ := by simp [Fix.Mem]

/-- **The intervals hold the term and the sums** for every angle `x` in `X`. -/
lemma mem_fixSeries {x : ℝ} {X : Fix} (hx : Fix.Mem prec x X) : ∀ n : ℕ,
    Fix.Mem prec (x ^ n / n.factorial) (fixSeries X n).1 ∧ (fixSeries X n).2.1 = ipowZ n ∧
    Fix.Mem prec (∑ m ∈ range n, x ^ m / m.factorial * (ipowZ m).1) (fixSeries X n).2.2.1 ∧
    Fix.Mem prec (∑ m ∈ range n, x ^ m / m.factorial * (ipowZ m).2) (fixSeries X n).2.2.2
  | 0 => by
    simp only [fixSeries, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, range_zero,
      sum_empty]
    exact ⟨by simpa using Fix.mem_ofInt prec 1, rfl, mem_zero, mem_zero⟩
  | n + 1 => by
    obtain ⟨h1, hi, h2, h3⟩ := mem_fixSeries hx n
    simp only [fixSeries, sum_range_succ, hi]
    refine ⟨?_, rfl, ?_, ?_⟩
    · have := Fix.mem_divNat n.succ_pos (Fix.mem_mul h1 hx)
      have e : x ^ (n + 1) / ((n + 1).factorial : ℝ) = x ^ n / n.factorial * x / (n + 1 : ℕ) := by
        rw [Nat.factorial_succ]
        push_cast
        have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
        field_simp
        ring
      rw [e]
      exact this
    · have := Fix.mem_add h2 (Fix.mem_scale (ipowZ n).1 h1)
      rwa [mul_comm ((ipowZ n).1 : ℝ)] at this
    · have := Fix.mem_add h3 (Fix.mem_scale (ipowZ n).2 h1)
      rwa [mul_comm ((ipowZ n).2 : ℝ)] at this

lemma cast_cosSum (r : ℚ) : ((cosSum r : ℚ) : ℝ) =
    ∑ m ∈ range terms, (r : ℝ) ^ m / m.factorial * (ipowZ m).1 := by
  simp only [cosSum, ipow_eq]
  push_cast
  rfl

lemma cast_sinSum (r : ℚ) : ((sinSum r : ℚ) : ℝ) =
    ∑ m ∈ range terms, (r : ℝ) ^ m / m.factorial * (ipowZ m).2 := by
  simp only [sinSum, ipow_eq]
  push_cast
  rfl

/-- Number of whole turns in `c` (nearest whole number to `c / (2 piLo)`). -/
def turns (c : ℚ) : ℤ := round (c / (2 * piLo))

/-- The checker's `turnsQ` (over `ℚ`, in `Defs`) is `turns`. -/
theorem turnsQ_eq (c : ℚ) :
    turnsQ c = turns c := by simp only [turnsQ, turns, Englib.roundQ_eq, Englib.roundQ_eq]

/-- `c` minus its whole turns, measured with `piLo`. -/
def reduce (c : ℚ) : ℚ := c - turns c * (2 * piLo)

/-- The checker's `reduceQ` (over `ℚ`, in `Defs`) is `reduce`. -/
theorem reduceQ_eq (c : ℚ) :
    reduceQ c = reduce c := by simp only [reduceQ, reduce, Englib.TrigBounds.turnsQ_eq]

/-- Error added by measuring the turns with `piLo`: `2 |k| (piHi − piLo)`. -/
def turnError (c : ℚ) : ℚ := 2 * |(turns c : ℚ)| * (piHi - piLo)

/-- The checker's `turnErrorQ` (over `ℚ`, in `Defs`) is `turnError`. -/
theorem turnErrorQ_eq (c : ℚ) :
    turnErrorQ c = turnError c :=
  by simp only [turnErrorQ, turnError, Englib.TrigBounds.turnsQ_eq, Rat.abs_eq_abs]

lemma abs_reduce_sub_le (c : ℚ) :
    |((reduce c : ℚ) : ℝ) - ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi))| ≤ (turnError c : ℝ) := by
  have h1 := piLo_lt
  have h2 := lt_piHi
  simp only [reduce, turnError]
  push_cast
  rw [show (c : ℝ) - (turns c : ℝ) * (2 * (piLo : ℝ)) - ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi))
    = 2 * (turns c : ℝ) * (Real.pi - piLo) by ring, abs_mul, abs_mul, abs_two,
    abs_of_pos (by linarith : (0 : ℝ) < Real.pi - piLo)]
  have : (0 : ℝ) ≤ 2 * |(turns c : ℝ)| := by positivity
  nlinarith

/-- The reduced angle is small enough for the sums. -/
def small (c : ℚ) : Bool := decide (|reduce c| / (terms + 1) ≤ 1 / 2)

/-- The checker's `smallQ` (over `ℚ`, in `Defs`) is `small`. -/
theorem smallQ_eq (c : ℚ) :
    smallQ c = small c := by simp only [smallQ, small, Englib.TrigBounds.reduceQ_eq, Rat.abs_eq_abs]

/-- `|sin c − sinSum r| ≤ tail r + turnError c` for the reduced angle `r`, when it is small
enough for the sums. -/
lemma abs_sin_sub_sinSum_reduce {c : ℚ} (h : small c = true) :
    |Real.sin c - (sinSum (reduce c) : ℝ)| ≤ (tail (reduce c) + turnError c : ℚ) := by
  have hs : |reduce c| / (terms + 1) ≤ 1 / 2 := of_decide_eq_true h
  have e : Real.sin c = Real.sin ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) :=
    (Real.sin_sub_int_mul_two_pi _ _).symm
  have hl := Real.abs_sin_sub_sin_le ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) (reduce c)
  have hr := abs_reduce_sub_le c
  rw [abs_sub_comm] at hr
  have ht := abs_sin_sub_sinSum hs
  push_cast
  rw [e]
  calc |Real.sin ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) - (sinSum (reduce c) : ℝ)|
      ≤ |Real.sin ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) - Real.sin (reduce c)| +
        |Real.sin (reduce c) - (sinSum (reduce c) : ℝ)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- `|cos c − cosSum r| ≤ tail r + turnError c` for the reduced angle `r`, when it is small
enough for the sums. -/
lemma abs_cos_sub_cosSum_reduce {c : ℚ} (h : small c = true) :
    |Real.cos c - (cosSum (reduce c) : ℝ)| ≤ (tail (reduce c) + turnError c : ℚ) := by
  have hs : |reduce c| / (terms + 1) ≤ 1 / 2 := of_decide_eq_true h
  have e : Real.cos c = Real.cos ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) :=
    (Real.cos_sub_int_mul_two_pi _ _).symm
  have hl := Real.abs_cos_sub_cos_le ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) (reduce c)
  have hr := abs_reduce_sub_le c
  rw [abs_sub_comm] at hr
  have ht := abs_cos_sub_cosSum hs
  push_cast
  rw [e]
  calc |Real.cos ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) - (cosSum (reduce c) : ℝ)|
      ≤ |Real.cos ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) - Real.cos (reduce c)| +
        |Real.cos (reduce c) - (cosSum (reduce c) : ℝ)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- A value and an error bound from an interval `S` that holds a sum, and an error `e` of the
sum: the lower end of `S` and, on the grid, its width plus `e` rounded up. -/
def fromFix (S : Fix) (e : ℚ) : ℚ × ℚ :=
  ((S.lo : ℚ) / 2 ^ prec, ((S.hi - S.lo + ⌈e * 2 ^ prec⌉ : ℤ) : ℚ) / 2 ^ prec)

/-- The checker's `fromFixQ` (over `ℚ`, in `Defs`) is `fromFix`. -/
theorem fromFixQ_eq (S : Fix) (e : ℚ) :
    fromFixQ S e = fromFix S e := rfl

/-- **`fromFix` keeps the bound**: if `y` is within `e` of a number `z` in `S`, it is within the
error of the value. -/
lemma abs_sub_fromFix {y z : ℝ} {S : Fix} {e : ℚ} (hz : Fix.Mem prec z S)
    (h : |y - z| ≤ (e : ℝ)) : |y - ((fromFix S e).1 : ℝ)| ≤ (fromFix S e).2 := by
  have h2 : (0 : ℝ) < 2 ^ prec := by positivity
  have c : e * 2 ^ prec ≤ ((⌈e * 2 ^ prec⌉ : ℤ) : ℚ) := Int.le_ceil _
  have c' : (e : ℝ) * 2 ^ prec ≤ ((⌈e * 2 ^ prec⌉ : ℤ) : ℝ) := by exact_mod_cast c
  have ce : (e : ℝ) ≤ ((⌈e * 2 ^ prec⌉ : ℤ) : ℝ) / 2 ^ prec := (le_div_iff₀ h2).2 c'
  simp only [Fix.Mem] at hz
  have h' := abs_le.1 h
  simp only [fromFix]
  push_cast
  rw [abs_le]
  have e1 : ((S.hi : ℝ) - S.lo + ⌈e * 2 ^ prec⌉) / 2 ^ prec =
      (S.hi : ℝ) / 2 ^ prec - (S.lo : ℝ) / 2 ^ prec + ((⌈e * 2 ^ prec⌉ : ℤ) : ℝ) / 2 ^ prec := by
    ring
  rw [e1]
  constructor <;> linarith [hz.1, hz.2, h'.1, h'.2]

/-- Sine and cosine of `c`, each a value and an error bound, from one series on fixed-point
intervals (`((0, 1), (0, 1))` when the angle is not small enough). -/
def sinCos (c : ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  if small c then
    let r := reduce c
    let s := fixSeries (Fix.ofRat prec r) terms
    let e := tail r + turnError c
    (fromFix s.2.2.2 e, fromFix s.2.2.1 e)
  else ((0, 1), (0, 1))

/-- The checker's `sinCosQ` (over `ℚ`, in `Defs`) is `sinCos`. -/
theorem sinCosQ_eq (c : ℚ) :
    sinCosQ c = sinCos c := by
  simp only [sinCosQ, sinCos, Englib.TrigBounds.tailQ_eq, Englib.TrigBounds.turnErrorQ_eq,
      Englib.TrigBounds.smallQ_eq, Englib.TrigBounds.fromFixQ_eq, Englib.TrigBounds.reduceQ_eq]

/-- Sine of `c`: a value and an error bound (`(sinCos c).1`). -/
def sinApprox (c : ℚ) : ℚ × ℚ := (sinCos c).1

/-- The checker's `sinApproxQ` (over `ℚ`, in `Defs`) is `sinApprox`. -/
theorem sinApproxQ_eq (c : ℚ) :
    sinApproxQ c = sinApprox c := by simp only [sinApproxQ, sinApprox, Englib.TrigBounds.sinCosQ_eq]

/-- Cosine of `c`: a value and an error bound (`(sinCos c).2`). -/
def cosApprox (c : ℚ) : ℚ × ℚ := (sinCos c).2

/-- The checker's `cosApproxQ` (over `ℚ`, in `Defs`) is `cosApprox`. -/
theorem cosApproxQ_eq (c : ℚ) :
    cosApproxQ c = cosApprox c := by simp only [cosApproxQ, cosApprox, Englib.TrigBounds.sinCosQ_eq]

/-- **`|sin c − value| ≤ error`.** -/
theorem abs_sin_sub_le (c : ℚ) : |Real.sin c - ((sinApprox c).1 : ℝ)| ≤ (sinApprox c).2 := by
  unfold sinApprox sinCos
  split_ifs with h
  · have hm := (mem_fixSeries (Fix.mem_ofRat prec (reduce c)) terms).2.2.2
    rw [← cast_sinSum] at hm
    exact abs_sub_fromFix hm (abs_sin_sub_sinSum_reduce h)
  · simpa using Real.abs_sin_le_one c

/-- **`|cos c − value| ≤ error`.** -/
theorem abs_cos_sub_le (c : ℚ) : |Real.cos c - ((cosApprox c).1 : ℝ)| ≤ (cosApprox c).2 := by
  unfold cosApprox sinCos
  split_ifs with h
  · have hm := (mem_fixSeries (Fix.mem_ofRat prec (reduce c)) terms).2.2.1
    rw [← cast_cosSum] at hm
    exact abs_sub_fromFix hm (abs_cos_sub_cosSum_reduce h)
  · simpa using Real.abs_cos_le_one c

/-- A fraction below `sin g`. -/
def sinLo (g : ℚ) : ℚ := (sinApprox g).1 - (sinApprox g).2

/-- The checker's `sinLoQ` (over `ℚ`, in `Defs`) is `sinLo`. -/
theorem sinLoQ_eq (g : ℚ) :
    sinLoQ g = sinLo g := by simp only [sinLoQ, sinLo, Englib.TrigBounds.sinApproxQ_eq]

/-- A fraction above `sin g`. -/
def sinHi (g : ℚ) : ℚ := (sinApprox g).1 + (sinApprox g).2

/-- The checker's `sinHiQ` (over `ℚ`, in `Defs`) is `sinHi`. -/
theorem sinHiQ_eq (g : ℚ) :
    sinHiQ g = sinHi g := by simp only [sinHiQ, sinHi, Englib.TrigBounds.sinApproxQ_eq]

/-- A fraction below `cos g`. -/
def cosLo (g : ℚ) : ℚ := (cosApprox g).1 - (cosApprox g).2

/-- The checker's `cosLoQ` (over `ℚ`, in `Defs`) is `cosLo`. -/
theorem cosLoQ_eq (g : ℚ) :
    cosLoQ g = cosLo g := by simp only [cosLoQ, cosLo, Englib.TrigBounds.cosApproxQ_eq]

/-- A fraction above `cos g`. -/
def cosHi (g : ℚ) : ℚ := (cosApprox g).1 + (cosApprox g).2

/-- The checker's `cosHiQ` (over `ℚ`, in `Defs`) is `cosHi`. -/
theorem cosHiQ_eq (g : ℚ) :
    cosHiQ g = cosHi g := by simp only [cosHiQ, cosHi, Englib.TrigBounds.cosApproxQ_eq]

lemma sinLo_le (g : ℚ) : (sinLo g : ℝ) ≤ Real.sin g := by
  have := abs_le.1 (abs_sin_sub_le g); simp only [sinLo]; push_cast; linarith

lemma le_sinHi (g : ℚ) : Real.sin g ≤ (sinHi g : ℝ) := by
  have := abs_le.1 (abs_sin_sub_le g); simp only [sinHi]; push_cast; linarith

lemma cosLo_le (g : ℚ) : (cosLo g : ℝ) ≤ Real.cos g := by
  have := abs_le.1 (abs_cos_sub_le g); simp only [cosLo]; push_cast; linarith

lemma le_cosHi (g : ℚ) : Real.cos g ≤ (cosHi g : ℝ) := by
  have := abs_le.1 (abs_cos_sub_le g); simp only [cosHi]; push_cast; linarith

/-- `|g| < π / 2` from `|g| < piLo / 2`. -/
lemma mem_half {g : ℚ} (h : |g| < piLo / 2) : -(Real.pi / 2) < g ∧ (g : ℝ) < Real.pi / 2 := by
  have h1 := piLo_lt
  have h2 : |(g : ℝ)| < (piLo : ℝ) / 2 := by exact_mod_cast h
  have := abs_lt.1 h2
  constructor <;> linarith [this.1, this.2]

/-- `|g| ≤ π / 2` from `|g| ≤ piLo / 2`. -/
lemma mem_half_le {g : ℚ} (h : |g| ≤ piLo / 2) : -(Real.pi / 2) ≤ g ∧ (g : ℝ) ≤ Real.pi / 2 := by
  have h1 := piLo_lt
  have h2 : |(g : ℝ)| ≤ (piLo : ℝ) / 2 := by exact_mod_cast h
  have := abs_le.1 h2
  constructor <;> linarith [this.1, this.2]

/-- `g` is shown below `arctan c`. -/
def tanBelow (g c : ℚ) : Prop := |g| < piLo / 2 ∧ sinHi g ≤ c * (if 0 ≤ c then cosLo g else cosHi g)

/-- The checker's `tanBelowQ` (over `ℚ`, in `Defs`) is `tanBelow`. -/
theorem tanBelowQ_eq (g c : ℚ) :
    tanBelowQ g c = tanBelow g c := by
  simp only [tanBelowQ, tanBelow, Englib.TrigBounds.sinHiQ_eq, Englib.TrigBounds.cosLoQ_eq,
      Englib.TrigBounds.cosHiQ_eq, Rat.abs_eq_abs]

/-- `g` is shown above `arctan c`. -/
def tanAbove (g c : ℚ) : Prop := |g| < piLo / 2 ∧ c * (if 0 ≤ c then cosHi g else cosLo g) ≤ sinLo g

/-- The checker's `tanAboveQ` (over `ℚ`, in `Defs`) is `tanAbove`. -/
theorem tanAboveQ_eq (g c : ℚ) :
    tanAboveQ g c = tanAbove g c := by
  simp only [tanAboveQ, tanAbove, Englib.TrigBounds.sinLoQ_eq, Englib.TrigBounds.cosLoQ_eq,
      Englib.TrigBounds.cosHiQ_eq, Rat.abs_eq_abs]

instance (g c : ℚ) : Decidable (tanBelow g c) := by unfold tanBelow; infer_instance

instance (g c : ℚ) : Decidable (tanAbove g c) := by unfold tanAbove; infer_instance

lemma le_arctan {g c : ℚ} (h : tanBelow g c) : (g : ℝ) ≤ Real.arctan c := by
  obtain ⟨h1, h2⟩ := mem_half h.1
  have hc : 0 < Real.cos g := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hs : Real.sin g ≤ c * Real.cos g := by
    refine (le_sinHi g).trans ?_
    have h3 : ((sinHi g : ℚ) : ℝ) ≤ ((c * (if 0 ≤ c then cosLo g else cosHi g) : ℚ) : ℝ) := by
      exact_mod_cast h.2
    refine h3.trans ?_
    split_ifs with h0
    · push_cast
      exact mul_le_mul_of_nonneg_left (cosLo_le g) (by exact_mod_cast h0)
    · push_cast
      exact mul_le_mul_of_nonpos_left (le_cosHi g) (by exact_mod_cast (not_le.1 h0).le)
  have ht : Real.tan g ≤ c := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hc]
    exact hs
  calc (g : ℝ) = Real.arctan (Real.tan g) := (Real.arctan_tan h1 h2).symm
    _ ≤ Real.arctan c := Real.arctan_strictMono.monotone ht

lemma arctan_le {g c : ℚ} (h : tanAbove g c) : Real.arctan c ≤ g := by
  obtain ⟨h1, h2⟩ := mem_half h.1
  have hc : 0 < Real.cos g := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hs : c * Real.cos g ≤ Real.sin g := by
    refine le_trans ?_ (sinLo_le g)
    have h3 : ((c * (if 0 ≤ c then cosHi g else cosLo g) : ℚ) : ℝ) ≤ ((sinLo g : ℚ) : ℝ) := by
      exact_mod_cast h.2
    refine le_trans ?_ h3
    split_ifs with h0
    · push_cast
      exact mul_le_mul_of_nonneg_left (le_cosHi g) (by exact_mod_cast h0)
    · push_cast
      exact mul_le_mul_of_nonpos_left (cosLo_le g) (by exact_mod_cast (not_le.1 h0).le)
  have ht : (c : ℝ) ≤ Real.tan g := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc]
    exact hs
  calc Real.arctan c ≤ Real.arctan (Real.tan g) := Real.arctan_strictMono.monotone ht
    _ = g := Real.arctan_tan h1 h2

/-- A fraction below `arctan c` (checked; `−piHi / 2` when the check fails). -/
def atanLo (c : ℚ) : ℚ := if tanBelow (atanGuessLo c) c then atanGuessLo c else -(piHi / 2)

/-- The checker's `atanLoQ` (over `ℚ`, in `Defs`) is `atanLo`. -/
theorem atanLoQ_eq (c : ℚ) :
    atanLoQ c = atanLo c := by simp only [atanLoQ, atanLo, Englib.TrigBounds.tanBelowQ_eq]

/-- A fraction above `arctan c` (checked; `piHi / 2` when the check fails). -/
def atanHi (c : ℚ) : ℚ := if tanAbove (atanGuessHi c) c then atanGuessHi c else piHi / 2

/-- The checker's `atanHiQ` (over `ℚ`, in `Defs`) is `atanHi`. -/
theorem atanHiQ_eq (c : ℚ) :
    atanHiQ c = atanHi c := by simp only [atanHiQ, atanHi, Englib.TrigBounds.tanAboveQ_eq]

/-- **`atanLo c ≤ arctan c`.** -/
theorem atanLo_le (c : ℚ) : (atanLo c : ℝ) ≤ Real.arctan c := by
  unfold atanLo
  split_ifs with h
  · exact le_arctan h
  · have := Real.neg_pi_div_two_lt_arctan c
    have := lt_piHi
    push_cast
    linarith

/-- **`arctan c ≤ atanHi c`.** -/
theorem le_atanHi (c : ℚ) : Real.arctan c ≤ (atanHi c : ℝ) := by
  unfold atanHi
  split_ifs with h
  · exact arctan_le h
  · have := Real.arctan_lt_pi_div_two c
    have := lt_piHi
    push_cast
    linarith

/-- `g` is shown below `arcsin c`. -/
def sinBelow (g c : ℚ) : Prop := |g| ≤ piLo / 2 ∧ sinHi g ≤ c

/-- The checker's `sinBelowQ` (over `ℚ`, in `Defs`) is `sinBelow`. -/
theorem sinBelowQ_eq (g c : ℚ) :
    sinBelowQ g c = sinBelow g c :=
  by simp only [sinBelowQ, sinBelow, Englib.TrigBounds.sinHiQ_eq, Rat.abs_eq_abs]

/-- `g` is shown above `arcsin c`. -/
def sinAbove (g c : ℚ) : Prop := |g| ≤ piLo / 2 ∧ c ≤ sinLo g

/-- The checker's `sinAboveQ` (over `ℚ`, in `Defs`) is `sinAbove`. -/
theorem sinAboveQ_eq (g c : ℚ) :
    sinAboveQ g c = sinAbove g c :=
  by simp only [sinAboveQ, sinAbove, Englib.TrigBounds.sinLoQ_eq, Rat.abs_eq_abs]

instance (g c : ℚ) : Decidable (sinBelow g c) := by unfold sinBelow; infer_instance

instance (g c : ℚ) : Decidable (sinAbove g c) := by unfold sinAbove; infer_instance

/-- A fraction below `arcsin c` (checked; `−piHi / 2` when the check fails). -/
def asinLo (c : ℚ) : ℚ := if sinBelow (asinGuessLo c) c then asinGuessLo c else -(piHi / 2)

/-- The checker's `asinLoQ` (over `ℚ`, in `Defs`) is `asinLo`. -/
theorem asinLoQ_eq (c : ℚ) :
    asinLoQ c = asinLo c := by simp only [asinLoQ, asinLo, Englib.TrigBounds.sinBelowQ_eq]

/-- A fraction above `arcsin c` (checked; `piHi / 2` when the check fails). -/
def asinHi (c : ℚ) : ℚ := if sinAbove (asinGuessHi c) c then asinGuessHi c else piHi / 2

/-- The checker's `asinHiQ` (over `ℚ`, in `Defs`) is `asinHi`. -/
theorem asinHiQ_eq (c : ℚ) :
    asinHiQ c = asinHi c := by simp only [asinHiQ, asinHi, Englib.TrigBounds.sinAboveQ_eq]

/-- **`asinLo c ≤ arcsin c`.** -/
theorem asinLo_le (c : ℚ) : (asinLo c : ℝ) ≤ Real.arcsin c := by
  unfold asinLo
  split_ifs with h
  · obtain ⟨h1, h2⟩ := mem_half_le h.1
    calc ((asinGuessLo c : ℚ) : ℝ) = Real.arcsin (Real.sin (asinGuessLo c)) :=
          (Real.arcsin_sin h1 h2).symm
      _ ≤ Real.arcsin c := Real.arcsin_le_arcsin ((le_sinHi _).trans (by exact_mod_cast h.2))
  · have := Real.neg_pi_div_two_le_arcsin c
    have := lt_piHi
    push_cast
    linarith

/-- **`arcsin c ≤ asinHi c`.** -/
theorem le_asinHi (c : ℚ) : Real.arcsin c ≤ (asinHi c : ℝ) := by
  unfold asinHi
  split_ifs with h
  · obtain ⟨h1, h2⟩ := mem_half_le h.1
    calc Real.arcsin c ≤ Real.arcsin (Real.sin (asinGuessHi c)) :=
          Real.arcsin_le_arcsin ((by exact_mod_cast h.2 : (c : ℝ) ≤ sinLo _).trans (sinLo_le _))
      _ = asinGuessHi c := Real.arcsin_sin h1 h2
  · have := Real.arcsin_le_pi_div_two c
    have := lt_piHi
    push_cast
    linarith

end TrigBounds

end Englib
