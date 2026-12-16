/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Communications.Routing.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Shortest routes

## Main definitions

* `Routing.Network`: one-way links with a length; `Routing.Network.Check`: exact check.

## Main statements

* `Routing.Network.le_length`: prices bound every route; `shortest`: **no route is shorter**.

## Implementation notes

Lengths are fixed (delay, cost, distance) and add up. Links that fail or fill up are not modelled.

## Tags

network, routing, shortest path

## Summary

- Contents: shortest routes
- Results: **no route is shorter**

## Field

ANZSRC 2020 `400604`
-/

@[expose] public section

namespace Englib

namespace Routing

namespace Network

variable (g : Network)

variable {g}

/-- **Prices bound every route.** -/
theorem le_length {p : ℕ → ℚ} (hp : g.Priced p) {r : List (ℕ × ℕ × ℚ)} {s t : ℕ}
    (h : g.IsRoute r s t) : p t - p s ≤ length r := by
  induction r generalizing s with
  | nil =>
    have e : s = t := h
    simp [length, e]
  | cons l r ih =>
    obtain ⟨hl, rfl, hr⟩ := h
    have a := hp l hl
    have b := ih hr
    simp only [length, List.map_cons, List.sum_cons] at b ⊢
    linarith

/-- **No route is shorter.** -/
theorem shortest {r r' : List (ℕ × ℕ × ℚ)} {s t : ℕ} {p : ℕ → ℚ} (h : g.Check r s t p)
    (h' : g.IsRoute r' s t) : length r ≤ length r' := by
  rw [h.2.2]
  exact le_length h.2.1 h'

end Network

end Routing

end Englib
