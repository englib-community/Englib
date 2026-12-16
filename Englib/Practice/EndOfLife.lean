/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.EndOfLife.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.FinRange

/-!
# End of life: is enough of the product reused or recycled?

At the end of its life, each part of a product goes one way: reused, recycled, burnt for
energy, or thrown away. A target asks that a share of the total mass be reused or recycled
(and sometimes a larger share be reused, recycled or burnt for energy).

## Main definitions

* `EndOfLife.total`, `EndOfLife.counted`: the total mass, and the mass of the parts that count.
* `EndOfLife.share`: the mass of the parts that count, out of the total.
* `EndOfLife.Check`: the mass that counts is at least the target share of the total.

## Main statements

* `EndOfLife.target_le`: **the share that counts is at least the target.**

## Implementation notes

This checks a product's design, part by part. `Environmental.Recycling` checks waste streams
instead (mass recycled out of mass produced).

Which ways count, and the target, are parameters: they come from the law or the customer that
sets the target. Masses are those at the end of life.

## Tags

end of life, recycling, circular economy, design for recycling

## Summary

- Contents: end of life: how much of a product is reused or recycled
- Results: **the share that counts meets the target**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.EndOfLife

variable {n : ℕ}

/-- **The share that counts is at least the target.** -/
theorem target_le {mass : Fin n → ℚ} {counts : Fin n → Bool} {target : ℚ}
    (h : Check mass counts target) : target ≤ share mass counts := by
  obtain ⟨-, hpos, hle⟩ := h
  unfold share
  rw [le_div_iff₀ hpos]
  exact hle

end Englib.EndOfLife
