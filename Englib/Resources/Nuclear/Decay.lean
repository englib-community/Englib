/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Resources.Nuclear.Decay.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Waiting for radioactivity to decay below a limit

A radioactive substance halves every *half-life*: after time `t` an amount `A₀` is down to
`A₀ · 2^(−t/T)`, with `T` its half-life. A waste package, a used part or a decommissioned plant
holds several substances; it may be handled or released once their total is below a limit.

`2^(−t/T)` is rarely a fraction. This module counts only the *whole* half-lives that have
passed, `⌊t/T⌋`: what is left is then at most `A₀ / 2^⌊t/T⌋`, a fraction, on the safe side.

## Main definitions

* `Decay.leftBound A₀ T t`: `A₀ / 2^⌊t/T⌋`.
* `Decay.Check`: the bounds of all substances add up to at most the limit.

## Main statements

* `Decay.left_le_bound`: **`A₀ · 2^(−t/T) ≤ A₀ / 2^⌊t/T⌋`** for `A₀ ≥ 0`, `T > 0`, `t ≥ 0`.
* `Decay.total_le`: **the total left at time `t` is at most the limit.**

## Implementation notes

Pure decay: no substance is made by the decay of another (no decay chains), no new activity
added. Any unit, the same for every substance (becquerels, grams, watts of decay heat).

## Tags

radioactive decay, half-life, waste, decommissioning, clearance

## Summary

- Contents: waiting for radioactivity to fall below a limit
- Results: **what is left is at most the limit** (safe-side bound)

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib.Decay

open Finset

/-- What is left of `A₀` after `t`, counting whole half-lives only: `A₀ / 2^⌊t/T⌋`. -/
def leftBound (A₀ T t : ℚ) : ℚ := A₀ / 2 ^ ⌊t / T⌋.toNat

/-- The checker's `leftBoundQ` (over `ℚ`, in `Defs`) is `leftBound`. -/
theorem leftBoundQ_eq (A₀ T t : ℚ) :
    leftBoundQ A₀ T t = leftBound A₀ T t := rfl

/-- **The exact check**: half-lives positive, amounts not negative, `t ≥ 0`, and the bounds add
up to at most `limit`. -/
def Check {n : ℕ} (A₀ T : Fin n → ℚ) (t limit : ℚ) : Prop :=
  0 ≤ t ∧ (∀ i, 0 ≤ A₀ i ∧ 0 < T i) ∧ ∑ i, leftBound (A₀ i) (T i) t ≤ limit

/-- The checker's `CheckQ` (over `ℚ`, in `Defs`) is `Check`. -/
theorem CheckQ_eq {n : ℕ} (A₀ T : Fin n → ℚ) (t limit : ℚ) :
    CheckQ A₀ T t limit = Check A₀ T t limit :=
  by simp only [CheckQ, Check, Englib.Decay.leftBoundQ_eq, Fin.sum_ofFn]

instance {n : ℕ} (A₀ T : Fin n → ℚ) (t limit : ℚ) : Decidable (Check A₀ T t limit) := by
  unfold Check; infer_instance

/-- **What is left is at most the bound**: `A₀ · 2^(−t/T) ≤ A₀ / 2^⌊t/T⌋`. -/
theorem left_le_bound {A₀ T t : ℚ} (hA : 0 ≤ A₀) (hT : 0 < T) (ht : 0 ≤ t) :
    (A₀ : ℝ) * (2 : ℝ) ^ (-(t / T : ℝ)) ≤ leftBound A₀ T t := by
  have hq : (0 : ℚ) ≤ t / T := div_nonneg ht hT.le
  set k := ⌊t / T⌋.toNat with hk
  have hkz : ((k : ℤ)) = ⌊t / T⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.2 hq)
  have hkle : ((k : ℚ)) ≤ t / T := by
    have := Int.floor_le (t / T)
    rw [← hkz] at this
    exact_mod_cast this
  have hkle' : ((k : ℝ)) ≤ (t / T : ℝ) := by
    have : ((k : ℚ) : ℝ) ≤ ((t / T : ℚ) : ℝ) := by exact_mod_cast hkle
    simpa using this
  have h2 : (2 : ℝ) ^ (-(t / T : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 : (2 : ℝ) ^ (-(k : ℝ)) = 1 / 2 ^ k := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hA' : (0 : ℝ) ≤ A₀ := by exact_mod_cast hA
  rw [h3] at h2
  have e : ((leftBound A₀ T t : ℚ) : ℝ) = (A₀ : ℝ) * (1 / 2 ^ k) := by
    simp only [leftBound, ← hk]
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h2 hA'

/-- **The total left at time `t` is at most the limit.** -/
theorem total_le {n : ℕ} {A₀ T : Fin n → ℚ} {t limit : ℚ} (h : Check A₀ T t limit) :
    ∑ i, (A₀ i : ℝ) * (2 : ℝ) ^ (-(t / T i : ℝ)) ≤ limit := by
  obtain ⟨ht, hp, hs⟩ := h
  calc ∑ i, (A₀ i : ℝ) * (2 : ℝ) ^ (-(t / T i : ℝ))
      ≤ ∑ i, (leftBound (A₀ i) (T i) t : ℝ) :=
        Finset.sum_le_sum fun i _ => left_le_bound (hp i).1 (hp i).2 ht
    _ = ((∑ i, leftBound (A₀ i) (T i) t : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ limit := by exact_mod_cast hs

end Englib.Decay
