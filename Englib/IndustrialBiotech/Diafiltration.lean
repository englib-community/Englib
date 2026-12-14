/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Diafiltration

Washing a retained product at constant volume with `N` diavolumes of buffer leaves a small solute
with the sieving coefficient `s` at `C₀ e^(−N s)`. More diavolumes never leave more.

## Main definitions

* `Diafiltration.left`.

## Main statements

* `Diafiltration.left_anti`: **more diavolumes, less left**.

## Implementation notes

Constant-volume diafiltration, a well-mixed tank and a constant sieving coefficient; binding to
the product slows the wash-out.

## Tags

diafiltration, ultrafiltration, sieving coefficient, buffer exchange

## Summary

- Contents: solute left after diafiltration
- Results: **more diavolumes, less left**

## Field

ANZSRC 2020 `310602`
-/

@[expose] public section

namespace Englib

namespace Diafiltration

/-- Concentration left: initial `C₀`, diavolumes `N`, sieving coefficient `s`. -/
noncomputable def left (C₀ N s : ℝ) : ℝ := C₀ * Real.exp (-(N * s))

/-- **More diavolumes, less left.** -/
theorem left_anti {C₀ N N' s : ℝ} (hC : 0 ≤ C₀) (hs : 0 ≤ s) (h : N ≤ N') :
    left C₀ N' s ≤ left C₀ N s := by
  unfold left
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.2
  nlinarith

end Diafiltration

end Englib
