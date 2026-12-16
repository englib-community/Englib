/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Finance.Savings.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Savings with compound interest

A sum `P` at a rate `r` a year grows to `P (1 + r)ⁿ` with compounding, `P (1 + n r)` without.

## Main definitions

* `Savings.compound`, `Savings.simple`.

## Main statements

* `Savings.simple_le_compound`: **compound interest is never less than simple interest**.
* `Savings.compound_mono`: a higher rate gives more.

## Tags

compound interest, savings, financial literacy

## Summary

- Contents: savings with compound interest
- Results: **compound interest is never less than simple interest**

## Field

ANZSRC 2020 `350205`
-/

@[expose] public section

namespace Englib

namespace Savings

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Compound growth. -/
def compound (P r : K) (n : ℕ) : K := P * (1 + r) ^ n

/-- The checker's `compoundQ` (over `ℚ`, in `Defs`) is `compound`. -/
theorem compoundQ_eq (P r : ℚ) (n : ℕ) :
    compoundQ P r n = compound P r n := rfl

/-- Simple growth. -/
def simple (P r : K) (n : ℕ) : K := P * (1 + n * r)

/-- The checker's `simpleQ` (over `ℚ`, in `Defs`) is `simple`. -/
theorem simpleQ_eq (P r : ℚ) (n : ℕ) :
    simpleQ P r n = simple P r n := rfl

/-- **Compound interest is never less than simple interest.** -/
theorem simple_le_compound {P r : K} (hP : 0 ≤ P) (hr : 0 ≤ r) (n : ℕ) :
    simple P r n ≤ compound P r n :=
  mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) hP

/-- A higher rate gives more. -/
theorem compound_mono {P r r' : K} (hP : 0 ≤ P) (hr : 0 ≤ r) (h : r ≤ r') (n : ℕ) :
    compound P r n ≤ compound P r' n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) n) hP

end Savings

end Englib
