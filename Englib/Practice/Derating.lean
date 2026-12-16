/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.Derating.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-!
# Derating: using parts well below their rating

A part's datasheet gives its *rating*: the most power, voltage, current or temperature it takes.
Designers keep each part well below it, by a *derating factor* from a rule they follow (for
example "at most 50% of the rated power for resistors"). Parts then last longer and survive
what the design did not foresee. The factors come from that rule: they are parameters here.

## Main definitions

* `Derating.Part`: a part's rating, its load in the design, and its derating factor.
* `Derating.Part.Ok`: the load is at most the factor times the rating.
* `Derating.Part.usage`: the share of the derated rating used.

## Main statements

* `Derating.Part.load_le_rating`: **a derated part is also within its rating.**
* `Derating.Part.room`: the room left, `factor × rating − load`, is not negative.

## Implementation notes

One quantity per entry: a part loaded in power and in voltage appears twice. The load is the
worst case the design sees (a producer computes it, for example with `robust`).

## Tags

derating, rating, reliability, electronic parts, design rules

## Summary

- Contents: parts kept below their rating
- Results: **a derated part is also within its rating**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Derating

namespace Part

variable (p : Part)

variable {p}

/-- **A derated part is also within its rating.** -/
theorem load_le_rating (h : p.Ok) : p.load ≤ p.rating := by
  obtain ⟨hf, hf1, hl, hle⟩ := h
  have hr : 0 ≤ p.rating := by
    by_contra hneg
    push Not at hneg
    nlinarith
  nlinarith

/-- **The room left is not negative.** -/
theorem room (h : p.Ok) : 0 ≤ p.factor * p.rating - p.load := by linarith [h.2.2.2]

end Part

end Englib.Derating
