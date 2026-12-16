/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Environmental.LakeBalance.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pollutant balance of a lake

A well-mixed lake of volume `V` with the outflow `Q`, receiving the load `W` of a pollutant that
decays at the rate `k`, settles at `W / (Q + k V)`. Faster decay never raises it.

## Main definitions

* `LakeBalance.concentration`.

## Main statements

* `LakeBalance.concentration_anti`: **faster decay, a cleaner lake**.

## Implementation notes

Steady state of one mixed tank with first-order decay; stratified lakes and sediment release
need more boxes.

## Tags

lake, mass balance, pollutant, first-order decay

## Summary

- Contents: steady pollutant level in a lake
- Results: **faster decay, a cleaner lake**

## Field

ANZSRC 2020 `401199`
-/

@[expose] public section

namespace Englib

namespace LakeBalance

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Concentration (g/m³): load `W` (g/day), outflow `Q` (m³/day), decay `k` (1/day), volume `V`
(m³). -/
def concentration (W Q k V : K) : K := W / (Q + k * V)

/-- The checker's `concentrationQ` (over `ℚ`, in `Defs`) is `concentration`. -/
theorem concentrationQ_eq (W Q k V : ℚ) :
    concentrationQ W Q k V = concentration W Q k V := rfl

/-- **Faster decay, a cleaner lake.** -/
theorem concentration_anti {W Q k k' V : K} (hW : 0 ≤ W) (hV : 0 ≤ V) (hpos : 0 < Q + k * V)
    (h : k ≤ k') : concentration W Q k' V ≤ concentration W Q k V :=
  div_le_div_of_nonneg_left hW hpos (by nlinarith)

end LakeBalance

end Englib
