/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Int.Sqrt

/-!
# Exact bounds of square roots

Two rational numbers around `√q`, for a rational `q ≥ 0`, checked by squaring: formulas with a
square root (an orbit speed, a flow through an orifice) can then be checked with exact
arithmetic.

## Main definitions

* `SqrtBounds.Box q lo hi`: `0 ≤ lo`, `lo² ≤ q`, `0 ≤ hi`, `q ≤ hi²` (decidable).
* `SqrtBounds.lo q`, `SqrtBounds.hi q`: candidates, to `digits` decimals.

## Main statements

* `SqrtBounds.lo_le`, `SqrtBounds.le_hi`: **`lo ≤ √q ≤ hi`** when `Box q lo hi` holds.

## Implementation notes

The candidates come from `Nat.sqrt` of `q` scaled by `10 ^ (2 digits)`; they are checked by
`Box`, never trusted.

## Tags

square root, interval, exact arithmetic

## Summary

- Contents: exact bounds of square roots
- Results: **`lo ≤ √q ≤ hi`**, checked by squaring
-/

@[expose] public section

namespace Englib

namespace SqrtBounds

/-- Decimals of the candidates. -/
def digits : ℕ := 12

/-- A candidate lower bound of `√q`. -/
def lo (q : ℚ) : ℚ := (Nat.sqrt ⌊q * 10 ^ (2 * digits)⌋.toNat : ℚ) / 10 ^ digits

/-- A candidate upper bound of `√q`. -/
def hi (q : ℚ) : ℚ := (Nat.sqrt ⌈q * 10 ^ (2 * digits)⌉.toNat + 1 : ℚ) / 10 ^ digits

/-- The bounds `lo ≤ √q ≤ hi` can be proved by squaring. -/
def Box (q l h : ℚ) : Prop := 0 ≤ l ∧ l ^ 2 ≤ q ∧ 0 ≤ h ∧ q ≤ h ^ 2

instance (q l h : ℚ) : Decidable (Box q l h) := by unfold Box; infer_instance

/-- `l ≤ √q` when `0 ≤ l` and `l² ≤ q`. -/
theorem le_sqrt {l q : ℚ} (h0 : 0 ≤ l) (h : l ^ 2 ≤ q) : (l : ℝ) ≤ √(q : ℝ) := by
  rw [show (l : ℝ) = √((l : ℝ) ^ 2) from (Real.sqrt_sq (by exact_mod_cast h0)).symm]
  exact Real.sqrt_le_sqrt (by exact_mod_cast h)

/-- `√q ≤ h` when `0 ≤ h` and `q ≤ h²`. -/
theorem sqrt_le {h q : ℚ} (h0 : 0 ≤ h) (hq : q ≤ h ^ 2) : √(q : ℝ) ≤ h := by
  rw [show (h : ℝ) = √((h : ℝ) ^ 2) from (Real.sqrt_sq (by exact_mod_cast h0)).symm]
  exact Real.sqrt_le_sqrt (by exact_mod_cast hq)

/-- **The lower bound holds.** -/
theorem lo_le {q l h : ℚ} (b : Box q l h) : (l : ℝ) ≤ √(q : ℝ) := le_sqrt b.1 b.2.1

/-- **The upper bound holds.** -/
theorem le_hi {q l h : ℚ} (b : Box q l h) : √(q : ℝ) ≤ h := sqrt_le b.2.2.1 b.2.2.2

end SqrtBounds

end Englib
