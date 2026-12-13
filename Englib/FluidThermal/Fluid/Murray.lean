/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Branching blood vessels (Murray's law)

In a laminar vessel of radius `r` carrying `Q`, the wall shear stress is `4 μ Q / (π r³)`. Murray's
law says that the flow is proportional to `r³`; at a branch, `r₀³ = r₁³ + r₂³`.

## Main definitions

* `Murray.wallShear`.

## Main statements

* `Murray.wallShear_cube`: **with `Q = k r³`, the shear stress does not depend on the radius**.
* `Murray.flow_split`: with `r₀³ = r₁³ + r₂³`, the flow is conserved at the branch.

## Implementation notes

Laminar (Poiseuille) flow, Newtonian blood, rigid vessels.

## Tags

Murray's law, wall shear stress, blood vessels, biomedical fluid mechanics

## Summary

- Contents: branching blood vessels (Murray)
- Results: **vessels that follow Murray's law all have the same wall shear stress**

## Field

ANZSRC 2020 `401203`
-/

@[expose] public section

namespace Englib

namespace Murray

/-- Wall shear stress (Pa): viscosity `μ` (Pa s), flow `Q` (m³/s), radius `r` (m). -/
noncomputable def wallShear (μ Q r : ℝ) : ℝ := 4 * μ * Q / (Real.pi * r ^ 3)

/-- **With `Q = k r³`, the shear stress does not depend on the radius.** -/
theorem wallShear_cube {μ k r : ℝ} (hr : r ≠ 0) : wallShear μ
    (k * r ^ 3) r = 4 * μ * k / Real.pi := by
  have := Real.pi_ne_zero
  unfold wallShear
  field_simp

/-- With `r₀³ = r₁³ + r₂³`, the flow is conserved at the branch. -/
theorem flow_split {k r₀ r₁ r₂ : ℝ} (h : r₀ ^ 3 = r₁ ^ 3 + r₂ ^ 3) :
    k * r₀ ^ 3 = k * r₁ ^ 3 + k * r₂ ^ 3 := by
  rw [h]
  ring

end Murray

end Englib
