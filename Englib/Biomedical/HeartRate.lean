/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Biomedical.HeartRate.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Heart rate from beat intervals

A monitor measures the time `RR` (s) between two heart beats. The rate is `60 / RR` beats per
minute (60 s in a minute).

## Main definitions

* `HeartRate.rate`.

## Main statements

* `HeartRate.rate_anti`: shorter intervals, higher rate.
* `HeartRate.mean_rate_ge`: **averaging the rates of two beats gives at least the rate of the mean
  interval**: the two ways of averaging disagree when the beats are uneven.

## Tags

heart rate, RR interval, ECG, biomedical instrumentation

## Summary

- Contents: heart rate from the beat intervals
- Results: **the mean of the rates is at least the rate of the mean interval**

## Field

ANZSRC 2020 `400305`
-/

@[expose] public section

namespace Englib

namespace HeartRate

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Heart rate (beats per minute) for an interval `RR` (s) between beats. -/
def rate (RR : K) : K := 60 / RR

/-- The checker's `rateQ` (over `ℚ`, in `Defs`) is `rate`. -/
theorem rateQ_eq (RR : ℚ) :
    rateQ RR = rate RR := rfl

/-- Shorter intervals, higher rate. -/
theorem rate_anti {a b : K} (ha : 0 < a) (h : a ≤ b) : rate b ≤ rate a :=
  div_le_div_of_nonneg_left (by norm_num) ha h

/-- **The mean of two rates is at least the rate of the mean interval.** -/
theorem mean_rate_ge {a b : K} (ha : 0 < a) (hb : 0 < b) :
    rate ((a + b) / 2) ≤ (rate a + rate b) / 2 := by
  unfold rate
  have key : (60 / a + 60 / b) / 2 - 60 / ((a + b) / 2) = 30 * (a - b) ^ 2 / (a * b * (a + b)) := by
    field_simp
    ring
  have : 0 ≤ 30 * (a - b) ^ 2 / (a * b * (a + b)) :=
    div_nonneg (by positivity) (mul_pos (mul_pos ha hb) (add_pos ha hb)).le
  linarith

end HeartRate

end Englib
