/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.OtherEngineering.Irrigation.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Irrigation water

The crop uses `Kc ET₀` (crop coefficient times reference evapotranspiration). Effective rain `Pe`
covers part of it; the system delivers a share `e` of what it takes.

## Main definitions

* `Irrigation.net`: `max 0 (Kc ET₀ - Pe)`.
* `Irrigation.gross`: `net / e`.

## Main statements

* `Irrigation.covers`: **the water reaching the crop plus the rain covers its need**.
* `Irrigation.net_le_gross`: losses mean taking more than the net need.
* `Irrigation.net_eq_zero`: enough rain, no irrigation.

## Implementation notes

`Kc` and `ET₀` come from local data (for example FAO-56 methods); leaching is not included.

## Tags

irrigation, evapotranspiration, agricultural engineering

## Summary

- Contents: how much water a crop needs
- Results: **the water applied plus the rain covers the crop**

## Field

ANZSRC 2020 `409901`
-/

@[expose] public section

namespace Englib

namespace Irrigation

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Net irrigation need (mm): crop coefficient `Kc`, reference evapotranspiration `ET₀` (mm),
effective rain `Pe` (mm). -/
def net (Kc ET₀ Pe : K) : K := max 0 (Kc * ET₀ - Pe)

/-- The checker's `netQ` (over `ℚ`, in `Defs`) is `net`. -/
theorem netQ_eq (Kc ET₀ Pe : ℚ) :
    netQ Kc ET₀ Pe = net Kc ET₀ Pe := rfl

/-- Gross irrigation (mm) for an efficiency `e`. -/
def gross (Kc ET₀ Pe e : K) : K := net Kc ET₀ Pe / e

/-- The checker's `grossQ` (over `ℚ`, in `Defs`) is `gross`. -/
theorem grossQ_eq (Kc ET₀ Pe e : ℚ) :
    grossQ Kc ET₀ Pe e = gross Kc ET₀ Pe e := by simp only [grossQ, gross, netQ_eq]

/-- **The water reaching the crop plus the rain covers the need.** -/
theorem covers {Kc ET₀ Pe e : K} (he : 0 < e) : Kc * ET₀ ≤ e * gross Kc ET₀ Pe e + Pe := by
  unfold gross net
  rw [mul_div_cancel₀ _ he.ne']
  have := le_max_right 0 (Kc * ET₀ - Pe)
  linarith

/-- Losses mean taking more than the net need. -/
theorem net_le_gross {Kc ET₀ Pe e : K} (he : 0 < e) (he1 : e ≤ 1) :
    net Kc ET₀ Pe ≤ gross Kc ET₀ Pe e := by
  unfold gross
  rw [le_div_iff₀ he]
  have : 0 ≤ net Kc ET₀ Pe := le_max_left _ _
  nlinarith

/-- Enough rain, no irrigation. -/
theorem net_eq_zero {Kc ET₀ Pe : K} (h : Kc * ET₀ ≤ Pe) : net Kc ET₀ Pe = 0 :=
  max_eq_left (by linarith)

end Irrigation

end Englib
