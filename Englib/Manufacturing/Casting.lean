/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Casting.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# When a casting freezes (Chvorinov)

The time for a casting to solidify grows as the square of its modulus `V / A` (volume over cooling
surface): `t = B (V/A)²`. A riser must freeze after the part it feeds.

## Main definitions

* `Casting.modulus`: `V / A`.
* `Casting.time`: `B M²`.

## Main statements

* `Casting.time_mono`: **a riser with a larger modulus freezes later**.
* `Casting.modulus_scale`: the same shape `k` times larger has `k` times the modulus, so `k²` the
  time.

## Implementation notes

The mould constant `B` depends on the metal and the mould; the exponent 2 is the usual one.

## Tags

casting, solidification, Chvorinov, riser

## Summary

- Contents: when a casting freezes (Chvorinov)
- Results: **a riser with a larger modulus freezes after the casting**

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib

namespace Casting

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Modulus (m): volume `V` (m³) over cooling area `A` (m²). -/
def modulus (V A : K) : K := V / A

/-- The checker's `modulusQ` (over `ℚ`, in `Defs`) is `modulus`. -/
theorem modulusQ_eq (V A : ℚ) :
    modulusQ V A = modulus V A := rfl

/-- Solidification time (s): mould constant `B` (s/m²), modulus `M` (m). -/
def time (B M : K) : K := B * M ^ 2

/-- The checker's `timeQ` (over `ℚ`, in `Defs`) is `time`. -/
theorem timeQ_eq (B M : ℚ) :
    timeQ B M = time B M := rfl

/-- **A riser with a larger modulus freezes later.** -/
theorem time_mono {B M M' : K} (hB : 0 ≤ B) (hM : 0 ≤ M) (h : M ≤ M') : time B M ≤ time B M' :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM h 2) hB

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The same shape `k` times larger has `k` times the modulus. -/
theorem modulus_scale {V A k : K} (hk : k ≠ 0) : modulus (k ^ 3 * V)
    (k ^ 2 * A) = k * modulus V A := by
  unfold modulus
  rcases eq_or_ne A 0 with h | h
  · simp [h]
  · field_simp

end Casting

end Englib
