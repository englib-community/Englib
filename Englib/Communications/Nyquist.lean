/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Communications.Nyquist.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Nyquist rate

Over a noiseless channel of bandwidth `B` (Hz) at most `2 B` symbols pass each second (Nyquist's
limit). With `2ᵏ` signal levels each symbol carries `k` bits.

## Main definitions

* `Nyquist.rate`: `2 B k` (bit/s).

## Main statements

* `Nyquist.enough_iff`: **a bit rate `R` fits exactly when `B ≥ R / (2 k)`**.
* `Nyquist.rate_mono`: more levels, more bits.

## Implementation notes

Noiseless channel: noise limits the number of levels (Shannon).

## Tags

data communications, Nyquist, bit rate

## Summary

- Contents: Nyquist bit rate
- Results: **a noiseless channel of bandwidth `B` with `2ᵏ` levels carries up to `2 B k` bit/s**

## Field

ANZSRC 2020 `400602`
-/

@[expose] public section

namespace Englib

namespace Nyquist

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Highest bit rate `2 B k` (bit/s). -/
def rate (B : K) (k : ℕ) : K := 2 * B * k

/-- The checker's `rateQ` (over `ℚ`, in `Defs`) is `rate`. -/
theorem rateQ_eq (B : ℚ) (k : ℕ) :
    rateQ B k = rate B k := rfl

/-- **The bit rate `R` fits exactly when `R / (2 k) ≤ B`.** -/
theorem enough_iff {B R : K} {k : ℕ} (hk : 0 < k) : R ≤ rate B k ↔ R / (2 * k) ≤ B := by
  unfold rate
  have : (0 : K) < k := by exact_mod_cast hk
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- More levels, more bits. -/
theorem rate_mono {B : K} (hB : 0 ≤ B) {k m : ℕ} (h : k ≤ m) : rate B k ≤ rate B m := by
  unfold rate
  have : (k : K) ≤ m := by exact_mod_cast h
  nlinarith

end Nyquist

end Englib
