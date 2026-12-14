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
# Treatment wetlands

A wetland of area `A` treating the flow `Q` removes a pollutant with the areal rate `k`; with plug
flow the outflow is `C₀ e^(−k A / Q)`. A larger wetland never gives a dirtier outflow.

## Main definitions

* `Wetland.outflow`.

## Main statements

* `Wetland.outflow_anti`: **a larger wetland, a cleaner outflow**.

## Implementation notes

Plug flow and first-order removal down to zero; real wetlands mix, keep a background level and
change with the season, so the rate must be fitted to the design method used.

## Tags

constructed wetland, first-order removal, k-C model

## Summary

- Contents: outflow of a treatment wetland
- Results: **a larger wetland, a cleaner outflow**

## Field

ANZSRC 2020 `410303`
-/

@[expose] public section

namespace Englib

namespace Wetland

/-- Outflow concentration: inflow `C₀`, rate `k` (m/day), area `A` (m²), flow `Q` (m³/day). -/
noncomputable def outflow (C₀ k A Q : ℝ) : ℝ := C₀ * Real.exp (-(k * A / Q))

/-- **A larger wetland, a cleaner outflow.** -/
theorem outflow_anti {C₀ k A A' Q : ℝ} (hC : 0 ≤ C₀) (hk : 0 ≤ k) (hQ : 0 < Q) (h : A ≤ A') :
    outflow C₀ k A' Q ≤ outflow C₀ k A Q := by
  unfold outflow
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.2
  have : k * A / Q ≤ k * A' / Q :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hk) hQ.le
  linarith

end Wetland

end Englib
