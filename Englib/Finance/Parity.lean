/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Finance.Parity.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Forward exchange rates (covered interest parity)

With a spot rate `S` (home currency per unit of foreign currency), home rate `i` and foreign rate
`j`, the forward rate without arbitrage is `F = S (1 + i) / (1 + j)`.

## Main definitions

* `Parity.forward`.
* `Parity.abroad`: one unit of home currency converted, invested abroad, converted back at `F`.

## Main statements

* `Parity.abroad_forward`: **at the parity forward rate, investing abroad gives the same as at
  home**.

## Implementation notes

No fees, no default, same term for both rates.

## Tags

interest rate parity, forward rate, exchange rate, international finance

## Summary

- Contents: forward exchange rates (interest rate parity)
- Results: **at the parity forward rate, investing at home or abroad gives the same**

## Field

ANZSRC 2020 `350207`
-/

@[expose] public section

namespace Englib

namespace Parity

variable {K : Type} [Field K]

/-- Forward rate. -/
def forward (S i j : K) : K := S * (1 + i) / (1 + j)

/-- The checker's `forwardQ` (over `ℚ`, in `Defs`) is `forward`. -/
theorem forwardQ_eq (S i j : ℚ) :
    forwardQ S i j = forward S i j := rfl

/-- Home currency after investing one unit abroad at `j` and converting back at `F`. -/
def abroad (S j F : K) : K := 1 / S * (1 + j) * F

/-- The checker's `abroadQ` (over `ℚ`, in `Defs`) is `abroad`. -/
theorem abroadQ_eq (S j F : ℚ) :
    abroadQ S j F = abroad S j F := rfl

/-- **At the parity forward rate, abroad = home.** -/
theorem abroad_forward {S i j : K} (hS : S ≠ 0) (hj : 1 + j ≠ 0) :
    abroad S j (forward S i j) = 1 + i := by
  unfold abroad forward
  field_simp

end Parity

end Englib
