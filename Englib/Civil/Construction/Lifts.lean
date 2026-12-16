/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Construction.Lifts.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-!
# Crane lifts: is each lift within the load chart?

A crane's load chart lists, for each radius (the distance from the crane's centre to the hook),
the largest load it may lift there. Between two listed radii, the usual rule is to read the
capacity at the next larger listed radius. A site may also allow only a share of the chart (for
example for a critical lift).

## Main definitions

* `Lifts.Sorted`: the chart's radii strictly increase.
* `Lifts.Check`: for each lift, a witness row: the next larger listed radius, and the load is
  at most the allowed share of the capacity there.

## Main statements

* `Lifts.within_chart`: **each lift's radius is at most the witness row's radius, every row
  before it has a smaller radius (so it is the next larger one), and the load is at most the
  allowed share of its capacity.**

## Implementation notes

The chart and the share are data: no crane is built in. The load includes the hook block and the
rigging.

## Tags

crane, lifting, load chart, construction

## Summary

- Contents: crane lifts against the load chart
- Results: **every lift within the chart, read at the next larger radius**

## Field

ANZSRC 2020 `400504`
-/

@[expose] public section

namespace Englib.Lifts

/-- In a sorted chart, radii grow along the rows. -/
theorem rad_mono {chart : Array (ℚ × ℚ)} (h : Sorted chart) :
    ∀ (d i : ℕ), i + d < chart.size → rad chart i ≤ rad chart (i + d)
  | 0, i, _ => le_rfl
  | d + 1, i, hd => (rad_mono h d i (by omega)).trans
      (h (i + d) (List.mem_range.2 (by omega))).le

/-- **Each lift is within the chart**: its row is the next larger listed radius, and the load
is at most the allowed share of the capacity there. -/
theorem within_chart {charts : Array (Array (ℚ × ℚ))} {share : ℚ} {m : ℕ} {crane : ℕ → ℕ}
    {r w : ℕ → ℚ} {row : ℕ → ℕ} (h : Check charts share m crane r w row) {k : ℕ} (hk : k < m) :
    let chart := charts.getD (crane k) #[]
    r k ≤ rad chart (row k) ∧ (∀ i < row k, rad chart i < r k) ∧
      w k ≤ share * cap chart (row k) := by
  obtain ⟨hs, hall⟩ := h
  obtain ⟨hc, hrow, hr, hprev, hw⟩ := hall k (List.mem_range.2 hk)
  refine ⟨hr, fun i hi => ?_, hw⟩
  rcases hprev with h0 | hp
  · omega
  · have := rad_mono (hs (crane k) (List.mem_range.2 hc)) (row k - 1 - i) i (by omega)
    rw [show i + (row k - 1 - i) = row k - 1 by omega] at this
    exact lt_of_le_of_lt this hp

end Englib.Lifts
