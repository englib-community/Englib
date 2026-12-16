/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Crane lifts: is each lift within the load chart?: definitions

The definitions of `Englib.Civil.Construction.Lifts` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400504`
-/

@[expose] public section

namespace Englib.Lifts

/-- The radius of row `i` of a chart of (radius, capacity) rows. -/
def rad (chart : Array (Rat × Rat)) (i : Nat) : Rat := (chart.getD i (0, 0)).1

/-- The capacity of row `i`. -/
def cap (chart : Array (Rat × Rat)) (i : Nat) : Rat := (chart.getD i (0, 0)).2

/-- The chart's radii strictly increase. -/
def Sorted (chart : Array (Rat × Rat)) : Prop :=
  ∀ i ∈ List.range (chart.size - 1), rad chart i < rad chart (i + 1)

/-- **The exact check.** Each chart is sorted; for each lift `k` (crane `crane k`, radius
`r k`, load `w k`), its row `row k` is in the chart, `r k ≤` its radius, the row before (if any)
has a smaller radius than `r k`, and `w k ≤ share × capacity`. -/
def Check (charts : Array (Array (Rat × Rat))) (share : Rat) (m : Nat) (crane : Nat → Nat)
    (r w : Nat → Rat) (row : Nat → Nat) : Prop :=
  (∀ c ∈ List.range charts.size, Sorted (charts.getD c #[])) ∧
  ∀ k ∈ List.range m,
    crane k < charts.size ∧ row k < (charts.getD (crane k) #[]).size ∧
    r k ≤ rad (charts.getD (crane k) #[]) (row k) ∧
    (row k = 0 ∨ rad (charts.getD (crane k) #[]) (row k - 1) < r k) ∧
    w k ≤ share * cap (charts.getD (crane k) #[]) (row k)

instance (charts : Array (Array (Rat × Rat))) (share : Rat) (m : Nat) (crane : Nat → Nat)
    (r w : Nat → Rat)
    (row : Nat → Nat) : Decidable (Check charts share m crane r w row) := by
  unfold Check Sorted; infer_instance

end Englib.Lifts
