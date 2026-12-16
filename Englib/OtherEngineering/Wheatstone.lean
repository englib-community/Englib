/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.OtherEngineering.Wheatstone.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wheatstone bridge

Four resistors in a bridge, fed by the voltage `E`. Strain gauges and many sensors sit in one arm:
the output is zero when the bridge is balanced and moves away when a resistance changes.

## Main definitions

* `Wheatstone.out`: output `E (R₁ / (R₁ + R₂) − R₄ / (R₃ + R₄))` (V).

## Main statements

* `Wheatstone.balanced_iff`: **zero output exactly when `R₁ R₃ = R₂ R₄`**.
* `Wheatstone.out_smul`: the output is proportional to the supply.

## Implementation notes

Ideal voltmeter (no current in the output), ideal wires.

## Tags

instrumentation, strain gauge, bridge circuit

## Summary

- Contents: Wheatstone bridge
- Results: **the bridge reads zero exactly when `R₁ R₃ = R₂ R₄`**

## Field

ANZSRC 2020 `409902`
-/

@[expose] public section

namespace Englib

namespace Wheatstone

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Bridge output `E (R₁ / (R₁ + R₂) − R₄ / (R₃ + R₄))` (V), supply `E`. -/
def out (E R₁ R₂ R₃ R₄ : K) : K := E * (R₁ / (R₁ + R₂) - R₄ / (R₃ + R₄))

/-- The checker's `outQ` (over `ℚ`, in `Defs`) is `out`. -/
theorem outQ_eq (E R₁ R₂ R₃ R₄ : ℚ) :
    outQ E R₁ R₂ R₃ R₄ = out E R₁ R₂ R₃ R₄ := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The bridge is balanced (zero output) exactly when `R₁ R₃ = R₂ R₄`.** -/
theorem balanced_iff {E R₁ R₂ R₃ R₄ : K} (hE : E ≠ 0) (h₁₂ : R₁ + R₂ ≠ 0)
    (h₃₄ : R₃ + R₄ ≠ 0) : out E R₁ R₂ R₃ R₄ = 0 ↔ R₁ * R₃ = R₂ * R₄ := by
  unfold out
  rw [mul_eq_zero, or_iff_right hE, sub_eq_zero, div_eq_div_iff h₁₂ h₃₄]
  constructor <;> intro h <;> linear_combination h

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The output is proportional to the supply voltage. -/
theorem out_smul (c E R₁ R₂ R₃ R₄ : K) : out (c * E) R₁ R₂ R₃ R₄ = c * out E R₁ R₂ R₃ R₄ := by
  unfold out
  ring

end Wheatstone

end Englib
