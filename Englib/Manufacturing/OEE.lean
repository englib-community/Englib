/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.OEE.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Overall equipment effectiveness

OEE multiplies availability (running time over planned time), performance (ideal cycle time times
pieces over running time) and quality (good pieces over all pieces).

## Main definitions

* `OEE.oee`: `a p q`.

## Main statements

* `OEE.oee_le`: with each factor in `[0, 1]`, OEE is at most each of them.
* `OEE.oee_eq`: **OEE is the ideal time of the good pieces over the planned time**.

## Tags

manufacturing, OEE, availability, performance, quality

## Summary

- Contents: overall equipment effectiveness (OEE)
- Results: **OEE is good output over the output possible in the planned time**

## Field

ANZSRC 2020 `401499`
-/

@[expose] public section

namespace Englib

namespace OEE

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- OEE from availability `a`, performance `p` and quality `q`. -/
def oee (a p q : K) : K := a * p * q

/-- The checker's `oeeQ` (over `ℚ`, in `Defs`) is `oee`. -/
theorem oeeQ_eq (a p q : ℚ) :
    oeeQ a p q = oee a p q := rfl

/-- With each factor in `[0, 1]`, OEE is at most each of them. -/
theorem oee_le {a p q : K} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : oee a p q ≤ a ∧ oee a p q ≤ p ∧ oee a p q ≤ q := by
  unfold oee
  have hap := mul_nonneg ha0 hp0
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hq1 hap, mul_le_mul_of_nonneg_left hp1 ha0]
  · nlinarith [mul_le_mul_of_nonneg_left hq1 hap, mul_le_mul_of_nonneg_right ha1 hp0]
  · have hap1 : a * p ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hap1 hq0]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **OEE is the ideal time of the good pieces over the planned time**: planned time `P`, running
time `R`, ideal cycle time `c`, pieces `N`, good pieces `G`. -/
theorem oee_eq {P R c N G : K} (hR : R ≠ 0) (hN : N ≠ 0) :
    oee (R / P) (c * N / R) (G / N) = c * G / P := by
  unfold oee
  field_simp

end OEE

end Englib
